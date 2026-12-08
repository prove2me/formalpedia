-- Prove2me | solution 1 for GlobalTheory.SphEis.ColImg.cT_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:08:29.481706+00:00
-- url     : https://prove2.me/submissions/ba09b05e-a5ac-4408-9e5b-2e721afdb2c1

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImages
import Theorems.hex_e9.hex_9c.Thm_P2M_GlobalTheory_SphEis_ColImg_cT_cT__23ccce48063a
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul
import Theorems.hex_68.hex_88.Thm_P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7
import Theorems.hex_d7.hex_cc.Thm_P2M_GlobalTheory_UnitarySplit_cT_cT__65cdfa7a426c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.ColImg
open Formalism.UG (cT_mul cT_one)
variable {S : Type} [CommRing S] (s : S →+* S)
namespace GlobalTheory.SphEis.ColImg
theorem _root_.solution {n a b : ℕ} (hs : ∀ x, s (s x) = x) (J : Matrix (Fin n) (Fin n) S) (hJ : cT s J = J)
    (M : Matrix (Fin n) (Fin a) S) (N : Matrix (Fin n) (Fin b) S) :
    cT s (cT s M * J * N) = cT s N * J * M := by
  rw [_root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, cT_cT' s hs, hJ, Matrix.mul_assoc]
end GlobalTheory.SphEis.ColImg
