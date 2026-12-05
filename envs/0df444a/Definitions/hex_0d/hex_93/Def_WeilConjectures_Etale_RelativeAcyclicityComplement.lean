-- Prove2me | Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement
-- name    : WeilConjectures_Etale_RelativeAcyclicityComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:47:17.593956+00:00
-- url     : https://prove2.me/theorems/0d9326fc-b6bd-5fee-902b-e123b3cfcec8
-- title:
--   Relative acyclicity passes to the cokernel of an injective hull
-- statement:
--   For $f:Y\to X$ and a set $\mathfrak B$ of étale $X$-schemes, `RelAcyclic f 𝔅 G` says $H^{q+1}(Y,G)=0$ and $\operatorname{Ext}^{q+1}(\mathbb Z[V\times_XY],G)=0$ for $V\in\mathfrak B$. With $0\to G\to I\to Q\to 0$ an injective hull sequence: it is short exact (`injSeq_shortExact`); $\operatorname{Ext}^{q+1}(A,Q)$ vanishes when $\operatorname{Ext}^{q+2}(A,G)$ does; relative acyclicity passes from $G$ to $Q$; and if $\mathfrak B$ generates the topology, $f_*$ of the sequence is short exact (`shortExact_map_injSeq`). This complements the published bundle on the Leray argument.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative acyclicity passes to the cokernel of an injective hull -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

section Step

variable (G : SmallEtaleAbelianSheaf Y)

lemma injSeq_shortExact : (injSeq G).ShortExact where
  exact := ShortComplex.exact_cokernel _

variable {G}

lemma ext_subsingleton_X₃ {A : SmallEtaleAbelianSheaf Y} (q : ℕ)
    (h : Subsingleton (Ext A G (q + 2))) : Subsingleton (Ext A (injSeq G).X₃ (q + 1)) := by
  refine ⟨fun x y ↦ ?_⟩
  have key : ∀ z : Ext A (injSeq G).X₃ (q + 1), z = 0 := fun z ↦ by
    obtain ⟨z₂, hz₂⟩ := Ext.covariant_sequence_exact₃ A (injSeq_shortExact G) z
      (show q + 1 + 1 = q + 2 by omega) (Subsingleton.elim _ _)
    rw [← hz₂, Ext.eq_zero_of_injective z₂, Ext.zero_comp]
  rw [key x, key y]

end Step

variable {f}

lemma RelAcyclic.X₃ {𝔅 : Set X.Etale} {G : SmallEtaleAbelianSheaf Y} (hG : RelAcyclic f 𝔅 G) :
    RelAcyclic f 𝔅 (injSeq G).X₃ :=
  ⟨fun q ↦ ext_subsingleton_X₃ q (hG.1 (q + 1)),
    fun V hV q ↦ ext_subsingleton_X₃ q (hG.2 V hV (q + 1))⟩

lemma shortExact_map_injSeq {𝔅 : Set X.Etale}
    (h𝔅 : ∀ U : X.Etale, Sieve.generate (fun V (_ : V ⟶ U) ↦ V ∈ 𝔅) ∈ smallEtaleSiteTopology X U)
    {G : SmallEtaleAbelianSheaf Y} (hG : RelAcyclic f 𝔅 G) :
    ((injSeq G).map (smallEtalePushforward f)).ShortExact := by
  have hS := injSeq_shortExact G
  have hex : ((injSeq G).map (smallEtalePushforward f)).Exact :=
    ShortComplex.exact_of_f_is_kernel _
      (KernelFork.mapIsLimit _ hS.fIsKernel (smallEtalePushforward f))
  refine ShortComplex.ShortExact.mk' hex ?_ ?_
  · exact (smallEtalePushforward f).map_mono (Injective.ι G)
  · have hls : Presheaf.IsLocallySurjective (smallEtaleSiteTopology X)
        ((smallEtalePushforward f).map (cokernel.π (Injective.ι G))).hom := by
      refine ⟨fun {U} s ↦ GrothendieckTopology.superset_covering _ ?_ (h𝔅 U)⟩
      rw [Sieve.generate_le_iff]
      intro V g hV
      exact surjective_app_of_ext_one _ hS _ (hG.2 V hV 0) _
    exact (Sheaf.isLocallySurjective_iff_epi' Ab
      ((smallEtalePushforward f).map (cokernel.π (Injective.ι G)))).mp hls

attribute [local instance] Ext.subsingleton_of_injective

end WeilConjectures.Etale


