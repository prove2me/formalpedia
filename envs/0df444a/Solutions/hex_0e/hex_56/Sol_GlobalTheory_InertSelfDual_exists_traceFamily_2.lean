-- Prove2me | solution 2 for GlobalTheory.InertSelfDual.exists_traceFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:44:00.539501+00:00
-- url     : https://prove2.me/submissions/c9a8732e-fe85-45cd-90ca-d423c9945429

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Theorems.hex_e6.hex_58.Thm_GlobalTheory_InertSelfDual_mem_of_trace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3a.hex_a2.Thm_GlobalTheory_AdelicU_SelfDual_exists_dualFamily_integers
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertSelfDual
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertSelfDual
theorem _root_.solution [Algebra.Unramified (𝓞 F) (𝓞 E)] :
    ∃ (k : ℕ) (s c : Fin k → 𝓞 E), ∀ e : E, ∑ i, Algebra.trace F E ((c i : E) * e) • (s i : E) = e := by
  obtain ⟨k, s, φ, hφ, hsum⟩ := GlobalTheory.AdelicU.SelfDual.exists_dualFamily_integers (F := F) (E := E)
  let D := LinearMap.BilinForm.toDual (Algebra.traceForm F E) (traceForm_nondegenerate F E)
  have hD : ∀ j x, Algebra.trace F E (D.symm (φ j) * x) = φ j x := fun j x => by
    have := LinearMap.BilinForm.apply_toDual_symm_apply (B := Algebra.traceForm F E)
      (hB := traceForm_nondegenerate F E) (φ j) x
    rw [Algebra.traceForm_apply] at this
    exact this
  have hc : ∀ j, D.symm (φ j) ∈ (algebraMap (𝓞 E) E).range := fun j =>
    mem_of_trace _ fun a => by rw [hD]; exact hφ a j
  choose c hc' using hc
  refine ⟨k, s, c, fun e => ?_⟩
  conv_rhs => rw [← hsum e]
  refine Finset.sum_congr rfl fun j _ => ?_
  show Algebra.trace F E (algebraMap (𝓞 E) E (c j) * e) • _ = _
  rw [hc', hD]
end GlobalTheory.InertSelfDual
