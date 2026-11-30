-- Prove2me | solution 1 for GlobalTheory.BiextInhab.subst_beOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:52:00.455796+00:00
-- url     : https://prove2.me/submissions/647ed96e-d354-4d9e-8311-79bebb20edba

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_bd.hex_f2.Thm_GlobalTheory_BiextInhab_exists_integral_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open GlobalTheory.ThStr Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BiextInhab
theorem _root_.solution {h : ZMod d → MvPowerSeries (ZMod d) ℂ_[l]} (hh : IsInv l h) (M : ℕ) (a b : ZMod d → ℕ)
    (ha : ∀ s, a (s - 2) = a s) (hb : ∀ s, b (s - 2) = b s) {Z : ZMod d → MvPowerSeries (Bool × ZMod d) ℂ_[l]}
    (hZ : ∀ s, Z s = a s • laAt (fun r => (false, r)) s + b s • laAt (fun r => (true, r)) s) :
    ∃ G ∈ serW l (Bool × ZMod d), subst Z (beOf M h) = (l : MvPowerSeries (Bool × ZMod d) ℂ_[l]) * G := by
  obtain ⟨T, hT0, hTW, hT⟩ := exists_integral_point (l := l) a b ha hb
  have hTZ : ∀ s, subst T (laK ℂ_[l] l d s) = Z s := fun s => (hT s).trans (hZ s).symm
  have hZs : HasSubst Z := hasSubst_of_constantCoeff_zero fun j => by
    rw [← hTZ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hT0) hT0 ((laK_idMod2 hl.out).1 j)
  refine ⟨(T 0 * T 1) ^ M, Subring.pow_mem _ (Subring.mul_mem _ (hTW 0) (hTW 1)) M, ?_⟩
  rw [beOf, ← substAlgHom_apply hZs, map_mul, map_pow, map_mul, map_natCast, substAlgHom_apply, substAlgHom_apply,
    hh.subst_eq hl.out hT0 hTZ, hh.subst_eq hl.out hT0 hTZ]
end GlobalTheory.BiextInhab
