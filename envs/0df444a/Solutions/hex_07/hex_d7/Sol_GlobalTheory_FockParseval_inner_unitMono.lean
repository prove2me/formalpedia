-- Prove2me | solution 1 for GlobalTheory.FockParseval.inner_unitMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:08:02.238204+00:00
-- url     : https://prove2.me/submissions/4c317e4a-4a6b-466d-8bec-7b508cdef62e

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_8f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalUnitMono
import Theorems.hex_e9.hex_16.Thm_GlobalTheory_FockParseval_conj_wt
import Theorems.hex_32.hex_d0.Thm_GlobalTheory_FockParseval_wt_mul_self
import Theorems.hex_8c.hex_48.Thm_GlobalTheory_FockSeq_mfact_cast
import Theorems.hex_0a.hex_2e.Thm_GlobalTheory_FockSeq_wt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FockParseval
open MvPolynomial GlobalTheory.FockSeq
variable {σ : Type} [DecidableEq σ]
namespace GlobalTheory.FockParseval
theorem _root_.solution {F : Fock σ} {v : F.H} {E : MvPowerSeries σ ℂ} (h : HasCoeff F v E) (α : σ →₀ ℕ) :
    inner ℂ (unitMono F α) v = wt α * MvPowerSeries.coeff α E := by
  have := wt_ne_zero α
  rw [unitMono, inner_smul_left, h α, ← mfact_cast, map_inv₀, conj_wt, ← wt_mul_self]
  field_simp
end GlobalTheory.FockParseval
