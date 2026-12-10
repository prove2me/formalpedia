-- Prove2me | solution 1 for Formalism.L2.DIV.tupAllUsed_of_TU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:48:45.773587+00:00
-- url     : https://prove2.me/submissions/1baa2bd2-f504-45ad-a417-cdeb6c4325e1

import Mathlib
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_76.hex_e0.Def_Formalism_LocalToGlobal_Divisibility_MemberDIV
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
import Theorems.hex_93.hex_16.Thm_Formalism_L2_DIV_tupAllUsed_of_cover
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.Rows Formalism.L2.Indef
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.BasicNotions.DV Formalism.L2.Col Formalism.L2.DIV.Member
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
  {X : Fields} {e : X.Tau → (X.E →+* D.what₂.LL)} {Pr : Primes (fieldsLL D X e)}
  {W : Wts (fieldsLL D X e) Pr.Word D.R} {Ch : Chars (fieldsLL D X e) Pr D.R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ} {Gc : ChGlob (fieldsLL D X e) D.R.m} {m2 : ℕ}
  {F : ColFam W Ch sel Sg Gc m2 D.what₂.Word} {hX : (fieldsLL D X e).Ok}
  {v0 : InfinitePlace D.what₂.LL} {TU : Finset (Tup X.F X.E D.what₂.LL Sg)}
  {Xg : Finset (Formalism.L2.Col.G0 X.E Pr.vGs D.R.r → D.what₂.LL)}
  {xiVal : Tup X.F X.E D.what₂.LL Sg → HeightOneSpectrum (𝓞 X.E) → D.what₂.LLˣ}
  {trIv : Fin D.R.m → (Formalism.L2.Col.LevOffI ∅ Pr.vGs ∅ × List ℕ → D.what₂.LL) →
    Formalism.L2.Col.LevOffI ∅ Pr.vGs ∅ × List ℕ → D.what₂.LL}
  {hE : ∀ x, (evGSD W Ch sel ((famM W Ch sel hX v0 TU Xg xiVal trIv).fam3.base3.μ0 : TupF (X := fieldsLL D X e) TU).1
      (rPsymF (R := D.R) Ch) (F.wd x)).Ok}
  {ev : ∀ (Zs : DefSub (famM W Ch sel hX v0 TU Xg xiVal trIv).fam3.amb3) (t : TupF (X := fieldsLL D X e) TU),
      (Fin (((famM W Ch sel hX v0 TU Xg xiVal trIv).side3 (rPsymF (R := D.R) Ch).grp (rPsymF (R := D.R) Ch).chr Zs).nV t) →
        D.what₂.LL) →ₗ[D.what₂.LL] V0X W Ch sel t.1 Xg (rPsymF (R := D.R) Ch)}
  {Sp : ∀ Zs, SPer ((colM F hX v0 TU Xg xiVal trIv hE ev).face Zs)}
namespace Formalism.L2.DIV
theorem _root_.solution (R : RestM F hX v0 TU Xg xiVal trIv hE ev Sp ex)
    (hTU : (↑TU : Set (Tup X.F X.E D.what₂.LL Sg)) ⊆
      insert ((famM W Ch sel hX v0 TU Xg xiVal trIv).A.μ0 : TupF (X := fieldsLL D X e) TU).1
        (Set.range fun w => (((famM W Ch sel hX v0 TU Xg xiVal trIv).indefDown R.S0).μ (D.plEq w)).1)) :
    TupAllUsed R.extendedDatum := by
  refine tupAllUsed_of_cover R.extendedDatum (fun t => ?_)
  obtain ⟨τ, hτ⟩ := t
  rcases hτ with h0 | hU
  · left
    exact Subtype.ext h0
  · rcases hTU hU with h1 | ⟨w, hw⟩
    · left
      exact Subtype.ext h1
    · right
      exact ⟨w, Subtype.ext hw.symm⟩
end Formalism.L2.DIV
