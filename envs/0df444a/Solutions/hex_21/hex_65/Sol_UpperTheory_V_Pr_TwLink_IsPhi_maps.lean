-- Prove2me | solution 1 for UpperTheory.V.Pr.TwLink.IsPhi.maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:55:40.862151+00:00
-- url     : https://prove2.me/submissions/dc4acd41-7104-4929-bb51-126509927474

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_54.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PhiMaps
import Theorems.hex_2e.hex_be.Thm_UpperTheory_V_Pr_TwLink_ofRep_tw_map
import Theorems.hex_b3.hex_bc.Thm_P2M_UpperTheory_V_Pr_TwLink_tw__map_2614b429c3f9
import Theorems.hex_6a.hex_88.Thm_UpperTheory_V_Pr_TwLink_IsPhi_maps_inc
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
  {F : Frame l (ResidueField O)} {n : ℕ} {G : W.GFrame l} {r : W.Resid G O n} (K : TwLink F r)
  {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
namespace UpperTheory.V.Pr
namespace TwLink.IsPhi
theorem _root_.solution {B : W.UniversalOrdinaryDeterminantRing r} {S : Space O F n} {Φ : B.B →ₐ[O] S.B} (h : K.IsPhi B S Φ)
    (f : S.A →ₐ[O] A') :
    B.u.Maps ((f.comp (S.inc.comp Φ) : B.B →ₐ[O] A') : B.B →+* A') (GDet.ofRep (K.tw (S.u.map (f : S.A →+* A'))))
      (K.twψ (S.u.map (f : S.A →+* A'))) := by
  obtain ⟨h1, h2⟩ := h.maps_inc
  refine ⟨?_, fun v i => ?_⟩
  · rw [← K.ofRep_tw_map, ← h1, (d_gmap _).2.1]
    rfl
  · rw [← K.twψ_map, ← h2]
    rfl
end TwLink.IsPhi
end UpperTheory.V.Pr
