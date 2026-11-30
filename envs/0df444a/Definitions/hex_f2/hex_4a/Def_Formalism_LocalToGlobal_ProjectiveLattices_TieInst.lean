-- Prove2me | Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_TieInst
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:58:49.699672+00:00
-- url     : https://prove2.me/theorems/f24a10ff-0978-5d7b-be8a-eb4d6dc8ff88
-- title:
--   Tie Inst
-- statement:
--   Definitions and structural lemmas for Tie Inst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieInst.lean

import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
import Definitions.hex_d9.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInstSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j}
def wRat (G : GlobalFamilyData (xplus X E hM) ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (k : Fin G.N) :
    ↥(Frac0 (xplus X E hM) la G.w) :=
  ⟨frac (xplus X E hM) la G.w 1 (emb (xplus X E hM) la G.N (X.inc wL (G.w k))),
    Algebra.subset_adjoin (frac_mem_Hfr (xplus X E hM) la G.w (by
      rw [add_zero_weight_one_eq]; exact emb_mem_Vw (xplus X E hM) la G.N wL (G.w k)))⟩
def GenericSectionMinimumIntegral (G : GlobalFamilyData (xplus X E hM) ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) : Prop :=
  FiniteDimensional (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w) →
    IsReduced (OsK (xplus X E hM) la G.w) → ∀ ζ : PtsG G la, (∀ k, 0 ≤ ord (unifO (xplus X E hM) la G.N) ζ (toOsK (xplus X E hM) la G.w (wRat G la k))) ∧
    ∃ k, ord (unifO (xplus X E hM) la G.N) ζ (toOsK (xplus X E hM) la G.w (wRat G la k)) = 0
end Formalism.L2.Pj


