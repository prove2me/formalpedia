-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.omegaPull_omegaTrace_of_secTrace_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:26:32.938307+00:00
-- url     : https://prove2.me/submissions/7e1ef066-418e-4e49-b35a-36c2d99d897a

import Mathlib
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_HodgeCoh_nsmul_app
import Theorems.hex_c4.hex_7e.Thm_GlobalTheory_HodgeCoh_hom_ext_affine
import Theorems.hex_63.hex_9c.Thm_GlobalTheory_HodgeCoh_omegaPull_toOmega


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k}
  {f : X' ⟶ X} [IsFinite f] [Etale f]
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (hf : f ≫ s = s') (j d : ℕ)
    (hd : ∀ (U : X.Opens) (hU : IsAffineOpen U), secTrace (f := f) s s' hU 1 = d) :
    omegaPull hf j ≫ omegaTrace hf j = d • 𝟙 (Omega s j) := by
  refine hom_ext_affine fun U hU y ↦ ?_
  obtain ⟨x, rfl⟩ := toOm_surjective (s := s) (j := j) hU y
  rw [nsmul_app, Scheme.Modules.Hom.comp_app]
  have e := omegaPull_toOmega hf j U x
  change (omegaTrace hf j).app U ((omegaPull hf j).val.app (op U) ((toOmega s j).app (op U) x)) = _
  rw [e, ← one_smul (Sec s' (f ⁻¹ᵁ U)) (formPull hf U j x)]
  erw [omegaTrace_toOm_smul_formPull hf j hU, hd U hU, Nat.cast_smul_eq_nsmul, map_nsmul]
  rfl
end GlobalTheory.HodgeCoh
