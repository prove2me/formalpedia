-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.zetaOf_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:05:40.012279+00:00
-- url     : https://prove2.me/submissions/4e92b674-f647-4aeb-ae8d-dedfaa703b37

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_83.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Theorems.hex_60.hex_9d.Thm_Formalism_IndefR_Cx_CxData_zetaOf_spec
import Theorems.hex_ef.hex_58.Thm_Formalism_IndefR_Cx_CxData_zetaOf_not

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (cv : CrdV A)
variable {eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t} {sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH} {d : X.MIDat fc}
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (hU : X.MIUnit d) (u : (fc X.zs).Dc.Mem) (t : Bs.Tup) :
    ∃ n : ℕ, 0 < n ∧ X.zetaOf d u t ^ n = 1 := by
  obtain ⟨n, hn, hpow⟩ := hU.2.2.1 u t
  by_cases h : ∃ k : K, Bs.v0.embedding k = d.ζC u t
  · refine ⟨n, hn, Bs.v0.embedding.injective ?_⟩
    rw [map_pow, X.zetaOf_spec u t h, hpow, map_one]
  · exact ⟨1, one_pos, by rw [X.zetaOf_not u t h, one_pow]⟩
end Formalism.IndefR.Cx.CxData
