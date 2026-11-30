-- Prove2me | solution 1 for UpperTheory.V.Pr.TwLink.tw_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:47:58.978655+00:00
-- url     : https://prove2.me/submissions/c882c9a9-b827-4588-b628-4e527b6bb568

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_54.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PhiMaps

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
    K.tw (ρ.map (f : A →+* A')) = (f : A →+* A').mapMatrix.toMonoidHom.comp (K.tw ρ) := by
  ext g i j
  change algebraMap O A' (K.κ g) * f (ρ.r (K.π g) i j) = f (algebraMap O A (K.κ g) * ρ.r (K.π g) i j)
  rw [map_mul, f.commutes]
end TwLink
end UpperTheory.V.Pr
