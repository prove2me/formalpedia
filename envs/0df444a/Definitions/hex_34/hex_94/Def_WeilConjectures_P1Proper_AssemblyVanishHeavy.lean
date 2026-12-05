-- Prove2me | Definitions.hex_34.hex_94.Def_WeilConjectures_P1Proper_AssemblyVanishHeavy
-- name    : WeilConjectures_P1Proper_AssemblyVanishHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:53:56.710697+00:00
-- url     : https://prove2.me/theorems/3494c45d-6bc4-54b3-acf9-ead8f6d5c34a
-- title:
--   Constructible torsion sheaves embed into sheaves whose classes are killed
-- statement:
--   For a local ring $A$ with maximal ideal $\mathfrak m$ and residue field $\kappa$, $p:\mathbb P^1_A\to\operatorname{Spec}A$ is the projection and $i:\mathbb P^1_\kappa\to\mathbb P^1_A$ the closed fibre. For $i:Z\to X$ and $n\in\mathbb N$, `KillsH1n i n G` says: every class $\xi\in H^1(Z,i^*G)$ is killed by $i^*m$ for some monomorphism $m:G\to G'$ with $nG'=0$. `TorsorClassHyp M` says that there are maps $\mathrm{cl}_X$ from finite étale $M$-torsors over $X$ to $H^1(X,M)$, for all schemes $X$, which are surjective, vanish exactly on the torsors with a section, and are compatible with pullback along equivariant cartesian squares (Lean `TorsorClass`). For $A$ noetherian henselian local, under `TorsorClassHyp M` for every finite $M$ and `ESurj0A48 A`, every constructible sheaf $D$ on $\mathbb P^1_A$ with $nD=0$ embeds into a sheaf $G$ with `KillsH1n i n G`.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.P1Proper.Assembly.killsH1n_biproduct` and `WeilConjectures.P1Proper.Assembly.killsH1n_pushforward` (imported as statements).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H) and its proof, p. 161. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 74.4 (tag 09Z7), p. 130. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a5.hex_b5.Thm_WeilConjectures_P1Proper_Assembly_killsH1n_biproduct
import Theorems.hex_77.hex_fb.Thm_WeilConjectures_P1Proper_Assembly_killsH1n_pushforward
import Definitions.hex_d5.hex_c0.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy2
import Definitions.hex_95.hex_57.Def_WeilConjectures_P1Proper_AssemblyVanish

attribute [local instance] WeilConjectures.P1Proper.Assembly.hasFiniteBiproducts_sheafV

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible torsion sheaves embed into sheaves whose classes are killed -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {X Y : Scheme.{0}} (π : Y ⟶ X) (n : ℕ)

variable {A : Type} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]

theorem exists_embedding_killsH1n (hT : ∀ (M : Ab.{1}) [Finite M], TorsorClassHyp M)
    (hE : ESurj0A48 A) (D : SmallEtaleAbelianSheaf (P1 A)) (hD : IsConstructibleTorsion D)
    (hnD : n • 𝟙 D = 0) :
    ∃ (G : SmallEtaleAbelianSheaf (P1 A)) (a : D ⟶ G), Mono a ∧ KillsH1n (iκ A) n G := by
  classical
  obtain ⟨r, Y, f, hf, M, hM, φ, hφ⟩ := EmbedGlobal.exists_mono_finitePushforwards_of_isConstructibleTorsion D hD
  have hl := fun l ↦ liftTors (f l) n (M l) hnD (φ ≫ biproduct.π _ l)
  choose ψ' hψ' using hl
  let G := ⨁ fun l ↦ (constPush (f l)).obj (LambdaInj.tors (M l) n)
  let a : D ⟶ G := biproduct.lift ψ'
  have hfac : a ≫ biproduct.map (fun l ↦ (constPush (f l)).map (kernel.ι (n • 𝟙 (M l)))) = φ := by
    refine biproduct.hom_ext _ _ fun l ↦ ?_
    rw [Category.assoc, biproduct.map_π, ← Category.assoc, biproduct.lift_π, hψ']
    rfl
  have : Mono (a ≫ biproduct.map
      (fun l ↦ (constPush (f l)).map (kernel.ι (n • 𝟙 (M l))))) := by rw [hfac]; exact hφ
  refine ⟨G, a, mono_of_mono a (biproduct.map fun l ↦ (constPush (f l)).map (kernel.ι (n • 𝟙 (M l)))),
    WeilConjectures.P1Proper.Assembly.killsH1n_biproduct _ n _ fun l ↦ ?_⟩
  have := hf l
  have := hM l
  exact WeilConjectures.P1Proper.Assembly.killsH1n_pushforward n (f l) (LambdaInj.tors (M l) n) (LambdaInj.nsmul_id_tors _ n)
    (hT _) hE

end WeilConjectures.P1Proper.Assembly


