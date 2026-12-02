-- Prove2me | Definitions.hex_55.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimResZetaX
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimResZetaX
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:43:00.76185+00:00
-- url     : https://prove2.me/theorems/5549c685-37f5-5ea7-8b5d-ce39e5bb63c0
-- title:
--   Prim Res Zeta X
-- statement:
--   Definitions and structural lemmas for Prim Res Zeta X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimResZetaX.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
namespace GlobalTheory.CompanionTheory.FRootCls
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem rho_succ (r : Roots l) (n : ℕ) : (r.ρ n).1 = (r.ρ (n + 1)).1 ^ l := by
  apply (clToC l).injective
  rw [map_pow, r.hρ, r.hρ, rootSeq_succ_pow]
theorem pow_div_succ (n : ℕ) : l ^ (n + 1) / l ^ n = l := by
  have h : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
  rw [pow_succ, Nat.mul_comm, Nat.mul_div_cancel _ h]
theorem zetaX_succ (r : Roots l) (M : Model l K) (n : ℕ) :
    (r.zetaX M n).1 = (r.zetaX M (n + 1)).1 ^ (l ^ (n + 1) / l ^ n) := by
  rw [pow_div_succ]
  change (pullback.snd _ _ : gb M ⟶ Spec (CommRingCat.of (PadicAlgCl l))).appTop.hom (toΓ _ (r.ρ n).1) =
    ((pullback.snd _ _ : gb M ⟶ Spec (CommRingCat.of (PadicAlgCl l))).appTop.hom (toΓ _ (r.ρ (n + 1)).1)) ^ l
  rw [rho_succ r n, map_pow, map_pow]
def lcRing (hL : LcSpec) (H : RIn l) (A : PAlg l) (hA : A.IsTest) (n : ℕ) : LocallyConstant (SU A) (ZMod (l ^ n)) →+* A.Acr n where
  toFun := lcA A n
  map_one' := (hL l H A hA n).2.1
  map_mul' := (hL l H A hA n).2.2.1
  map_zero' := map_zero _
  map_add' := map_add _
def rootSys (hO : InOp) (hR : InRed) (hRR : RedRoot) (r : Roots l) (M : Model l K) (i : ℤ) : Hl l (sch.obj (gb M)) (0 : ℕ) i :=
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  ⟨fun n => rootClass i (r.zetaX M n), fun n =>
    hRR hO hR (l ^ (n + 1)) (l ^ n) (pow_dvd_pow l n.le_succ) i (gb M) (r.zetaX M (n + 1)) (r.zetaX M n) (zetaX_succ r M n)⟩
end GlobalTheory.CompanionTheory.FRootCls


