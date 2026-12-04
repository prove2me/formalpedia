-- Prove2me | solution 1 for GlobalTheory.Cong.closedAtL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:50.558293+00:00
-- url     : https://prove2.me/submissions/c801ff7d-a42d-476f-badd-597a032fe2ad

import Mathlib
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.Cong
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}
namespace GlobalTheory.Cong
theorem _root_.solution (H₁ : ClosedDR) (H₂ : JumpsKept) : ClosedAtL := by
  intro E Ω _ _ _ _ _ l _ a ha P AI hT w A hA O _ _ _ Bw hBw J r hr hss C hC hρ
  classical
  set h : ℕ := Finset.univ.sup fun τ : E →+* Qbar l => ((J τ).map Int.natAbs).sum
  have hb : ∀ τ, ∀ n ∈ J τ, |n| ≤ h := fun τ n hn => by
    have h1 : n.natAbs ≤ ((J τ).map Int.natAbs).sum := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hn)
    have h2 : ((J τ).map Int.natAbs).sum ≤ h :=
      Finset.le_sup (f := fun τ : E →+* Qbar l => ((J τ).map Int.natAbs).sum) (Finset.mem_univ τ)
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1.trans h2
  have hdr := H₁ E Ω l a ha P AI hT w A hA O Bw hBw h r hr hss C hC fun ρ hm =>
    ⟨(hρ ρ hm).1, (hρ ρ hm).2.1, fun τ LL' τ' hi => ⟨J τ, (hρ ρ hm).2.2 τ LL' τ' hi, hb τ⟩⟩
  exact ⟨⟨hdr.1, H₂ E Ω l a ha P AI hT w A hA O Bw hBw J r hr hdr.1 C hC fun ρ hm =>
    ⟨(hρ ρ hm).1, (hρ ρ hm).2.1, (hρ ρ hm).2.2⟩⟩, hdr.2⟩
end GlobalTheory.Cong
