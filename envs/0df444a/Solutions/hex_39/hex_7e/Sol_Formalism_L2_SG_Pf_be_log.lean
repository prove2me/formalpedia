-- Prove2me | solution 1 for Formalism.L2.SG.Pf.be_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:47:07.673142+00:00
-- url     : https://prove2.me/submissions/ab6aecd8-ccb8-4f03-aab9-c3659b867a7f

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hOK : M.OK) (hBB : StepBB P) {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) :
    be H t = qF F ^ Nat.log (qF F) (be H t) ∧ Nat.log (qF F) (be H t) < ⌊P.Hp⌋₊ := by
  have hq2 := two_le_residue_card hOK
  obtain ⟨_, hle, ⟨i, hi⟩, _⟩ := hBB d t ht
  rw [hi, Nat.log_pow (by omega)]
  refine ⟨rfl, ?_⟩
  have h1 : i < qF F ^ i := Nat.lt_pow_self (by omega)
  have h2 : qF F ^ i ≤ ⌊P.Hp⌋₊ := Nat.le_floor (by rw [← hi]; exact hle)
  omega
end Formalism.L2.SG.Pf
