-- Prove2me | Definitions.hex_b1.hex_fe.Def_RPLib_FX_EC1b_027
-- name    : RPLib_FX_EC1b_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:25:46.769036+00:00
-- url     : https://prove2.me/theorems/b1feed73-2917-5783-b064-294bcb70e110
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 027
-- statement:
--   File 027 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_TwOf`: S4-EtArith-C1b, (O1) sub-target S5 prep: twisted specialization for a GIVEN twisted stabiliser `g`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_1e.hex_f6.Def_RPLib_FX_EC1b_010
import Definitions.hex_cc.hex_c9.Def_RPLib_FX_EC1b_018
import Definitions.hex_57.hex_d4.Def_RPLib_FX_EC1b_021

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 027

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_TwOf`: S4-EtArith-C1b, (O1) sub-target S5 prep: twisted specialization for a GIVEN twisted stabiliser `g`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_TwOf =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S5 prep: twisted specialization for a GIVEN twisted stabiliser `g`

`c1g_fib_twS`, `c1g_sp_pull_twS`, `c1g_sp_tr` only give `∃ g`; S5 needs the property of `g`
(`conj g 𝔓_{t₁} = τ̃_S 𝔓_{t₂}`, as produced by `c1g_exists_conj_P1`). The `_of` variants take `g` and that property.
The proofs are those of the originals with the `obtain` removed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtArithB1 RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

section TwOf

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] (τA : A ≃+* A)
  (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))
  (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r)) (Λ : Type) [CommRing Λ]

include hθ hS in
/-- `c1g_sp_pull_twS` for a GIVEN twisted stabiliser `g`: `sp_{t₂} ∘ tr_θ = c1gEinv S ∘ g ∘ sp_{t₁}`. -/
theorem c1g_sp_pull_twS_of (g : Gal (genPt A))
    (hg0 : ∀ b, b ∈ PP A t₁ ↔ galB (conj A g) b ∈ c1gP1 A τA S hS t₂) : ∀ (G : EtSh Λ (Spec (CommRingCat.of A))) (x : stalk Λ G t₁),
    (spMap k A t₂ ht₂ ((pull (EtArithA.specAut τA).hom Λ).obj G)).hom
        (((pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt t₂)).inv.app G).hom
          (((EtPBC.C1.stalkMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
            (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) Λ).app G).hom x)) =
      (c1gEinv A τA S hS Λ G).hom (galRep Λ G (genPt A) g ((spMap k A t₁ ht₁ G).hom x)) := by
  -- from Def_RP_EtArith_C1b_FibS.lean (`c1g_fib_twS`)
  have hg := c1g_fib_twS_of k A τA S hS t₁ t₂ ht₁ ht₂ θ hθ g hg0
  intro G x
  -- from Def_RP_EtPBC_C1_Psi.lean (`exists_germ`), Def_RP_EtSpecial_Sp.lean (`spMap_germ`)
  obtain ⟨j, z, rfl⟩ := EtPBC.C1.exists_germ (geomPtAt t₁) G.obj x
  -- from Def_RP_EtArith_C1b_SpPull.lean (`c1g_trT_germ`, v2)
  refine (congrArg (spMap k A t₂ ht₂ ((pull (EtArithA.specAut τA).hom Λ).obj G)).hom
      (c1g_trT_germ A τA t₁ t₂ θ hθ Λ G j.1 j.2 z)).trans
    ((spMap_germ k A t₂ ht₂ ((pull (EtArithA.specAut τA).hom Λ).obj G) _ _ _).trans (Eq.trans ?_
      (congrArg (fun v => (c1gEinv A τA S hS Λ G).hom (galRep Λ G (genPt A) g v))
        (spMap_germ k A t₁ ht₁ G j.1 j.2 z)).symm))
  refine Eq.trans ?_ (c1g_einv_galRep_germ A τA S hS Λ G g j.1 _ z).symm
  exact congrArg (fun p => ((geomPtAt (genPt A)).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj j.1)
    p ((pull (EtArithA.specAut τA).hom Λ).obj G).obj).hom (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z))
    (hg j.1 j.2)

/-- `c1g_sp_tr` for a GIVEN twisted stabiliser `g` of `𝔓_t` (`conj g 𝔓_t = τ̃_S 𝔓_t`). -/
theorem c1g_sp_tr_of (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    (ℓ : Spec (CommRingCat.of (geomPtAt t).Ω) ⟶ Spec (CommRingCat.of (geomPtAt t).Ω))
    (wX : (geomPtAt t).pt ≫ (EtArithA.specAut τA).hom = ℓ ≫ (geomPtAt t).pt) (g : Gal (genPt A))
    (hg0 : ∀ b, b ∈ PP A t ↔ galB (conj A g) b ∈ c1gP1 A τA S hS t) :
    ∀ (G : EtSh Λ (Spec (CommRingCat.of A))) (x : stalk Λ G t),
      (spMap k A t ht ((pull (EtArithA.specAut τA).hom Λ).obj G)).hom
          (((ptSq (EtArithA.specAut τA).hom (geomPtAt t) (geomPtAt t) ℓ wX).stalkTr G).hom x) =
        (c1gEinv A τA S hS Λ G).hom (galRep Λ G (genPt A) g ((spMap k A t ht G).hom x)) := by
  have hg := c1g_sp_pull_twS_of k A τA S hS t t ht ht (Spec.preimage ℓ).hom
    (c1g_theta_of_lift A τA t ℓ wX) Λ g hg0
  intro G x
  have hl : Spec.map (CommRingCat.ofHom (Spec.preimage ℓ).hom) = ℓ := by
    rw [CommRingCat.ofHom_hom]
    exact Spec.map_preimage ℓ
  rw [c1g_stalkTr_eq, ← c1g_stalkMor_congr A t Λ (EtArithA.specAut τA).hom _ ℓ hl
    (thS_w A τA t t (Spec.preimage ℓ).hom (c1g_theta_of_lift A τA t ℓ wX)) wX.symm]
  exact hg G x

end TwOf

end RamanujanPetersson.Degeneration

end


end


