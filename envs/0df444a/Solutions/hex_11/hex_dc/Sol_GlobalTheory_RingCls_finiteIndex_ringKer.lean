-- Prove2me | solution 1 for GlobalTheory.RingCls.finiteIndex_ringKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:30.915298+00:00
-- url     : https://prove2.me/submissions/4b192ca2-0ee4-45b9-81f5-0d0d68a62035

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_3b.hex_40.Thm_GlobalTheory_RingCls_map_congr_unit
import Theorems.hex_9b.hex_3f.Thm_GlobalTheory_RingCls_finiteIndex_of_congr
import Theorems.hex_34.hex_12.Thm_GlobalTheory_RingCls_art_eq_one
import Theorems.hex_88.hex_a7.Thm_GlobalTheory_RingCls_art_surjective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0a.hex_8b.Thm_GlobalTheory_HeckeGal_continuous_liftAb
import Theorems.hex_27.hex_45.Thm_GlobalTheory_HeckeGal_liftAb_toAb
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_HeckeGal_toAb_surjective
import Theorems.hex_c6.hex_ac.Thm_P2M_GlobalTheory_HeckeGal_continuous_of_isOpen_ker__a1c5cff15c2b
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable (c : Ω ≃+* Ω) (l : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
namespace GlobalTheory.RingCls
theorem _root_.solution [IsTotallyComplex E] {a : Ideles E →* Gab E Ω} (ha : IsGlobalArtin a) (hl : l.Prime) :
    (ringKer c l Q).FiniteIndex := by
  have hc : (commutator (G E Ω)).topologicalClosure ≤ (art c l Q).ker := by
    rw [ker_art]
    refine le_sInf ?_
    rintro _ ⟨B, _, _, φ, -, ho, -, -, rfl⟩
    exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker φ) (φ.ker.isClosed_of_isOpen ho)
  let π : Gab E Ω →* RingClass c l Q := QuotientGroup.lift _ (art c l Q) hc
  have hπ : ∀ σ, π (toAb E Ω σ) = art c l Q σ := fun _ => rfl
  have hs : Function.Surjective (π.comp a) := fun x => by
    obtain ⟨σ, rfl⟩ := art_surjective c l Q x
    obtain ⟨y, hy⟩ := ha.quot.surjective (toAb E Ω σ)
    exact ⟨y, by rw [MonoidHom.comp_apply, hy, hπ]⟩
  have hi : (π.comp a).ker.FiniteIndex := by
    refine finiteIndex_of_congr Q _ (fun k => ?_) fun x hx hQ => ?_
    · have hk : diagUnits E k ∈ a.ker := by
        rw [ha.ker]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨k, rfl⟩)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hk, map_one]
    · obtain ⟨σ, hσ⟩ := toAb_surjective (a x)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← hσ, hπ, art_eq_one, mem_ringKer]
      rintro _ ⟨B, _, _, φ, hB, ho, -, hu, rfl⟩
      let _ : TopologicalSpace B := ⊥
      have : DiscreteTopology B := ⟨rfl⟩
      have hφ : Continuous φ := continuous_of_isOpen_ker' φ ho
      have hψ : Continuous ((liftAb φ hφ).comp a) := (continuous_liftAb φ hφ).comp ha.quot.continuous
      have := map_congr_unit hl hB Q ((liftAb φ hφ).comp a) ((isOpen_discrete {1}).preimage hψ)
        (fun v hv y hy => by
          obtain ⟨A, hA⟩ := exists_isPlaceOver Ω v
          obtain ⟨τ, hτ, e⟩ := (ha.ine v A hA _).1 ⟨y, hy, rfl⟩
          rw [MonoidHom.comp_apply, ← e, liftAb_toAb, hu v hv A hA τ hτ]) hx hQ
      rwa [MonoidHom.comp_apply, ← hσ, liftAb_toAb] at this
  have : Finite (π.comp a).range := by
    have := Subgroup.finite_quotient_of_finiteIndex (H := (π.comp a).ker)
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (π.comp a)).toEquiv
  have : Finite (G E Ω ⧸ ringKer c l Q) :=
    Finite.of_surjective (fun x : (π.comp a).range => (x.1 : RingClass c l Q)) fun x => ⟨⟨x, hs x⟩, rfl⟩
  exact Subgroup.finiteIndex_of_finite_quotient
end GlobalTheory.RingCls
