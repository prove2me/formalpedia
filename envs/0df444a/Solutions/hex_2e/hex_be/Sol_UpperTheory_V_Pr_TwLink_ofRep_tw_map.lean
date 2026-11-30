-- Prove2me | solution 1 for UpperTheory.V.Pr.TwLink.ofRep_tw_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:01:28.554895+00:00
-- url     : https://prove2.me/submissions/0304bff7-16b1-43db-a394-ec8b96d52b9f

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_54.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PhiMaps
import Theorems.hex_38.hex_58.Thm_UpperTheory_V_Pr_TwLink_tw_map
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
namespace TwLink
theorem _root_.solution (f : A →ₐ[O] A') (ρ : NRep F n A) :
    (GDet.ofRep (K.tw ρ)).map (f : A →+* A') = GDet.ofRep (K.tw (ρ.map (f : A →+* A'))) := by
  rw [K.tw_map, (d_gmap (GDet.ofRep (K.tw ρ))).2.2.2]
end TwLink
end UpperTheory.V.Pr
