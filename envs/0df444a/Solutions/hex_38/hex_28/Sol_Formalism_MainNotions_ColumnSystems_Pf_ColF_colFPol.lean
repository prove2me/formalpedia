-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ColF.colFPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:32.857869+00:00
-- url     : https://prove2.me/submissions/9a3fea72-f36b-4bc6-bbf6-5ddf08ff1571

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
import Theorems.hex_a2.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lamS_injective
import Theorems.hex_b9.hex_95.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_mem_Pol_rename
import Theorems.hex_08.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_posS_mono
import Theorems.hex_97.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_position_le_segment_end
import Theorems.hex_c3.hex_3f.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iffW
import Theorems.hex_68.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_KKc_eq
import Theorems.hex_aa.hex_44.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_HomD
import Theorems.hex_3a.hex_16.Thm_Formalism_MainNotions_LemmaBAlt_letG_HomD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O]
  {β : GlobalTheory X} (j : Fin (numSeg X.TT)) (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ)
namespace Formalism.MainNotions.ColumnSystems.Pf.ColF
theorem _root_.solution (h2 : 2 ≤ numSeg X.TT) (I'' : ℤ → Finset (Fin X.m)) (c : ℤ) :
    fCS C0 CE1 CE2 mu X β j ka O I'' c ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (dgCS C0 CE1 CE2 mu X β j ka c) := by
  classical
  have hF : KKc X.p X.n' (O := O) (LLseg X j) 1 (zS X j) (muP (nuS C0 CE1 CE2 mu X β j) ka) c
      (Jc (nuS C0 CE1 CE2 mu X β j) (2 * segS X.TT j + 1) c (I'' c)) ∈ Pol (KK O) (1 + X.m)
        (dgS X.p (posS X j) (muP (nuS C0 CE1 CE2 mu X β j) ka) c (2 * segS X.TT j + 1 + 1) (zS X j)) := by
    rw [KKc_eq]
    unfold Pol
    rw [mem_restrictSupport_iff]
    intro m hm
    exact ZZ_HomD X.p (letG X.p X.n' (O := O) (LLseg X j) 1) (LLseg X j).pos _ c (posS_mono X j)
      (letG_HomD X.p X.n' (LLseg X j) 1) (2 * segS X.TT j + 1 + 1) le_rfl (zS X j) (fun i _ _ => position_le_segment_end X j i) _ m
      (Finset.mem_coe.1 hm)
  have := mem_Pol_rename (lamS X j) (lamS_injective X j h2) (Nat.add_comm 1 X.m) _ _ hF
  have this' := mem_Pol_iffW.1 this
  refine mem_Pol_iffW.2 fun l m hm => ?_
  refine (this' l m hm).trans ?_
  unfold dgCS
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> rfl
end Formalism.MainNotions.ColumnSystems.Pf.ColF
