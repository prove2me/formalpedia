-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam.sameTypes_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:15:49.594166+00:00
-- url     : https://prove2.me/submissions/14a96694-938f-4262-9882-d75354fb8e7f

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_dd.hex_dc.Thm_Formalism_L2_DIV_BlockDat_sameTypes_self
import Theorems.hex_4a.hex_b2.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_mono
import Theorems.hex_ea.hex_ea.Thm_Formalism_L2_DIV_DefFam_inBlock_rows
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] (F : DefFam K G Pl0 T J)
variable {F}
variable (F)
namespace Formalism.L2.DIV.DefFam
theorem _root_.solution {s : ℕ} (h : F.Ok s) (P : Subgroup G) (ψ : P →* Kˣ) {Zs : DefSub F.amb}
    (hin : Zs.InBlock) :
    (F.R F.μ0).Z0 (F.lvl P ψ) (Zs.Z F.μ0) ≤
      (F.R F.μ0).inV0 (F.lvl P ψ) (Col.eigSum (F.R F.μ0).op (F.IsType (F.R F.μ0) id)) :=
  ((F.R F.μ0).good_part_coordinates_mono _ (inBlock_rows hin F.μ0)).trans
    ((F.R F.μ0).sameTypes_self (F.lvl P ψ) h.conj (h.what₂ F.μ0) h.irr)
end Formalism.L2.DIV.DefFam
