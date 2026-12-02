-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.redg_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:44:37.246703+00:00
-- url     : https://prove2.me/submissions/8142b2be-7b84-43c0-ba41-d7eb4b9ac51d

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_82.hex_14.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_qred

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
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
variable (l : ℕ) (Kt : ℕ → Cx.{1} W) (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W))
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution {b b' m : ℕ} (hbb : b ≤ b') (hb : b' ≤ m) {c : ℕ} (h : m ≤ c) (i : ℕ) (x : (quo l (Kt m) b').X i) :
    (redg l (Kt c) hbb).f i ((tr l Kt ψ hb h).f i x) =
      (tr l Kt ψ (hbb.trans hb) h).f i ((redg l (Kt m) hbb).f i x) := by
  induction c, h using Nat.le_induction with
  | base => rw [tr_self_f, tr_self_f]
  | succ c hc ih =>
    rw [tr_succ_f l Kt ψ hb hc, tr_succ_f l Kt ψ (hbb.trans hb) hc, redg_qred, ih]
end GlobalTheory.CompanionTheory.TowFlat
