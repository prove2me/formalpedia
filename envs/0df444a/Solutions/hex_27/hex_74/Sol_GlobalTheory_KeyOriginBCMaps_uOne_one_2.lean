-- Prove2me | solution 2 for GlobalTheory.KeyOriginBCMaps.uOne_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:46:18.242242+00:00
-- url     : https://prove2.me/submissions/14063b34-e9be-434a-b4ba-b3338b45333b

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_6c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosureBaseChangeMapsAndRetraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth GlobalTheory.KeyOriginBC
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁] {f : A →+* A₁}
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
theorem solution :
    ((uOne A R DA S : GenFib A₁ R₁ →+* EM A R A₁ R₁ DA S) : Over β →+* EM A R A₁ R₁ DA S) (1 : Over β) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
