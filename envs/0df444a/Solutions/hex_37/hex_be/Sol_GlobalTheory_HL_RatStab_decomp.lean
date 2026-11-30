-- Prove2me | solution 1 for GlobalTheory.HL.RatStab.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:50:28.613708+00:00
-- url     : https://prove2.me/submissions/b69b090d-02aa-45dc-9d78-77b2e44329fc

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_7d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCommonStabiliserEqPairingMatrixStabiliser
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserRationalUnitriangularPairs
import Theorems.hex_c4.hex_f2.Thm_GlobalTheory_HL_RatStab_hfR_add
import Theorems.hex_fd.hex_e2.Thm_GlobalTheory_HL_RatStab_hfR_smulr
import Theorems.hex_3e.hex_40.Thm_GlobalTheory_HL_RatStab_bcL_apply
import Theorems.hex_51.hex_a7.Thm_GlobalTheory_HL_RatStab_sc_mul_sci
import Theorems.hex_19.hex_b9.Thm_GlobalTheory_HL_RatStab_herm_bc
import Theorems.hex_8e.hex_23.Thm_GlobalTheory_HL_RatStab_gp_scale
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HL_RatStab_bc_gg
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_HL_FrameStab_spanTo_top
import Theorems.hex_e9.hex_59.Thm_GlobalTheory_HL_RatExt_rational_extend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.RatStab
open GlobalTheory.HL.FrameStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {A : Places F E sig} {r k : ℕ} (G : GFrames A r k) (p : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.HL.RatStab
theorem _root_.solution : LinearIndependent E (gg G) ∧ IsCompl (Submodule.span E (Set.range (gg G))) (Wc G) ∧
    ∀ x ∈ Wc G, A.bc p x ∈ (G.S p).W0 := by
  haveI := (A.loc p).lf
  haveI := (A.loc p).char0
  haveI : Nontrivial (A.loc p).Ep :=
    Module.nontrivial_of_finrank_pos (R := (A.loc p).Fp) (by rw [(A.loc p).rank]; norm_num)
  obtain ⟨hli, hco, -⟩ := GlobalTheory.FrameBasic.main (A.L p) r k (G.S p)
  have hME : (G.S p).ME = Submodule.span (A.loc p).Ep (Set.range (Sum.elim (G.S p).f (G.S p).f')) := by
    rw [Frames.ME, spanTo_top, spanTo_top, Set.Sum.elim_range, Submodule.span_union]
  have hinjbc : Function.Injective (A.bc (n := k + 2 * r + 1) p) := (RatExt.rational_extend A _ p).1

  have hind : LinearIndependent E (gg G) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (bcL A p _) hc
    simp only [map_sum, map_smulₛₗ, map_zero, bcL_apply, bc_gg, smul_smul] at h1
    have h2 := Fintype.linearIndependent_iff.1 hli _ h1 i
    apply (A.loc p).ιE.injective
    rw [map_zero]
    linear_combination sc G p (idx i) * h2 - (A.loc p).ιE (c i) * sc_mul_sci G p (idx i)

  have hW : ∀ x ∈ Wc G, A.bc p x ∈ (G.S p).W0 := by
    intro x hx y hy
    rw [hME] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have h0 : B G x (gg G i) = 0 := congrFun (LinearMap.mem_ker.1 hx) i
      rw [gp_scale, hfR_smulr, herm_bc, h0, map_zero, mul_zero]
    | zero => simp [hf]
    | add a b _ _ ha hb => rw [hfR_add, ha, hb, add_zero]
    | smul c a _ ha => rw [hfR_smulr, ha, mul_zero]

  have hM : ∀ m ∈ Submodule.span E (Set.range (gg G)), A.bc p m ∈ (G.S p).ME := by
    intro m hm
    have : Submodule.span E (Set.range (gg G)) ≤ Submodule.comap (bcL A p _) (G.S p).ME := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show A.bc p (gg G i) ∈ (G.S p).ME
      rw [bc_gg, hME]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact this hm
  have hdis : ∀ m ∈ Submodule.span E (Set.range (gg G)), m ∈ Wc G → m = 0 := by
    intro m hm hw
    apply hinjbc
    have h0 : A.bc p m = 0 := Submodule.disjoint_def.1 hco.disjoint _ (hM m hm) (hW m hw)
    rw [h0]
    funext i
    simp [Places.bc]
  refine ⟨hind, ⟨Submodule.disjoint_def.2 hdis, codisjoint_iff.2 ?_⟩, hW⟩

  set M := Submodule.span E (Set.range (gg G))
  have hinj : Function.Injective ((Phi G).comp M.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    have := hdis m m.2 (LinearMap.mem_ker.2 hm)
    exact (Submodule.mem_bot E).2 (Subtype.ext this)
  have hrk : Module.finrank E M = Module.finrank E (Fin (r + 1) ⊕ Fin (r + 1) → E) := by
    rw [finrank_span_eq_card hind, Module.finrank_fintype_fun_eq_card]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).1 hinj
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, hm⟩ := hsurj (Phi G x)
  refine Submodule.mem_sup.2 ⟨m, m.2, x - m, ?_, by abel⟩
  rw [Wc, LinearMap.mem_ker, map_sub]
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at hm
  rw [hm, sub_self]
end GlobalTheory.HL.RatStab
