-- Prove2me | Definitions.hex_7b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecPairApply
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecPairApply
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:26:09.825269+00:00
-- url     : https://prove2.me/theorems/7bd5f120-d869-5dd4-93aa-4b7bc65e5810
-- title:
--   Sec Pair Apply
-- statement:
--   Definitions and structural lemmas for Sec Pair Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CompanionTheory.EdgeProduct
variable {q : ℕ} {C : Type 1} [Category.{0} C]
def secPair (P : Probe C q) (i i' : ℤ) (s t r : ℕ) (h : s + t = r) :
    Pairing ((P.res i).K s) ((P.res i').K t) ((P.res (i + i')).K r) where
  μ c := LinearMap.mk₂ ℤ
    (fun (a : Sec ((GlobalTheory.EtC.res _ (tw q i)).X (s : ℤ)) (P.U c)) (b : Sec ((GlobalTheory.EtC.res _ (tw q i')).X (t : ℤ)) (P.U c)) =>
      (twPair q i i').mul (P.U c) (s : ℤ) (t : ℤ) (r : ℤ) (by omega) a b)
    (fun a a' b => by simp)
    (fun n a b => by simp)
    (fun a b b' => by simp)
    (fun n a b => by simp)
  nat {c c'} φ x y := ((twPair q i i').nat (P.S.map φ).unop (s : ℤ) (t : ℤ) (r : ℤ) (by omega) x y).symm
def resPair [NeZero q] (hK : KapMul) (hT : InTw) (P : Probe C q) (i i' : ℤ) :
    ResPair (P.res i) (P.res i') (P.res (i + i')) (mulP (lcF P.S q)) where
  μ := secPair P i i'
  ι c x y := hK hT q i i' (P.U c) (P.ζ c) x y
  leib s t r h c x y := by
    have e := (twPair q i i').leibniz (P.U c) (s : ℤ) (t : ℤ) (r : ℤ) (by omega) x y
    have e2 : ((s : ℤ).negOnePow : ℤˣ) • (twPair q i i').mul (P.U c) (s : ℤ) ((t : ℤ) + 1) ((r : ℤ) + 1) (by omega) x
        (Sec.map ((GlobalTheory.EtC.res _ (tw q i')).d (t : ℤ) ((t : ℤ) + 1)) y) =
        (-1 : ℤ) ^ s • (twPair q i i').mul (P.U c) (s : ℤ) ((t : ℤ) + 1) ((r : ℤ) + 1) (by omega) x
        (Sec.map ((GlobalTheory.EtC.res _ (tw q i')).d (t : ℤ) ((t : ℤ) + 1)) y) := by
      rw [Units.smul_def, Int.coe_negOnePow_natCast]
    rw [e2] at e
    exact e
end GlobalTheory.CompanionTheory.EdgeProduct


