-- Prove2me | Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv
-- name    : Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:28:40.850877+00:00
-- url     : https://prove2.me/theorems/c2f1e11a-3b7b-4ba1-8ae6-622468d9e67f
-- title:
--   Dv Conv
-- statement:
--   Definitions and structural lemmas for Dv Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ChkDv
open Formalism.BasicNotions
def toT {K : Type} [Field K] {G : Type} [Group G] (T : Formalism.MainNotions.PrimeDegreeVariant.GoodSet K G) : PI.Dv.GoodSet K G :=
  { S := T.S, finS := T.finS, decS := T.decS, W := T.W, acgW := T.acgW, modW := T.modW, fdW := T.fdW, ntW := T.ntW,
    tau := T.tau, irr := T.irr, inj := T.inj }
def toP {K : Type} [Field K] {G : Type} [Group G] (P : Formalism.MainNotions.PrimeDegreeVariant.Pair K G) : PI.Dv.Pair K G := ⟨P.H, P.chi⟩
def toM {K : Type} [Field K] {σ : K →+* ℂ} {G : Type} [Group G] [Fintype G] {T : Formalism.MainNotions.PrimeDegreeVariant.GoodSet K G}
    {EE : Type} [AddCommGroup EE] [Module ℂ EE] {ρE : Representation ℂ G EE}
    (M : Formalism.MainNotions.PrimeDegreeVariant.GMap K σ G T EE ρE) : PI.Dv.GMap K σ G (toT T) EE ρE :=
  { VK := M.VK, acgK := M.acgK, modK := M.modK, fdK := M.fdK, rhoK := M.rhoK, V := M.V, acgV := M.acgV, modV := M.modV,
    rho := M.rho, j := M.j, j_indep := M.j_indep, j_span := M.j_span, j_eq := M.j_eq, good := M.good, io := M.io,
    io_eq := M.io_eq }
end ChkDv


