-- Prove2me | solution 2 for UpperTheory.Gal.CertificateRingHomMap.th_rat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:40.914913+00:00
-- url     : https://prove2.me/submissions/f1655f4c-c7a8-47d4-a4c6-3160a89c350d

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_80.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_InvTMemSim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.LFun (KGL IsSatVecGL heckeVec satEig)
open GlobalTheory.CongL (SatU)
open GlobalTheory.Cong (Apart)
open scoped Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (γ : Gam0 E n) : th (rat γ) = rat (th0 γ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
