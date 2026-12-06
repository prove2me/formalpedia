-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.mem_R_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:30:52.401204+00:00
-- url     : https://prove2.me/submissions/c4a0fb1a-758a-4ef3-9b46-835fcb965b91

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
omit [IsNonarchimedeanLocalField K] [IsModuleTopology K B]
theorem solution [MeasurableSpace B] (L : LocE K B) (G : SplitG L) (μ : Measure B) (x : B) :
    x ∈ (Model.mk L (some G) μ).R ↔ (G.e x).1 ∈ 𝒪[K] ∧ ((G.e x).1 - (G.e x).2) / (G.q : K) ∈ 𝒪[K] := by
  have hq0 : (G.q : K) ≠ 0 := fun e => G.q_irr.ne_zero (Subtype.ext e)
  simp only [Model.R, Subring.mem_comap, Subring.mem_map, RingHom.mem_eqLocus, RingHom.comp_apply,
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, hc⟩, e⟩
    have e1 : (a : K) = (G.e x).1 := congrArg Prod.fst e
    have e2 : (b : K) = (G.e x).2 := congrArg Prod.snd e
    have e3 : (a : K) - b = G.q * c := congrArg Subtype.val hc
    rw [← e1, ← e2, e3, mul_div_cancel_left₀ _ hq0]
    exact ⟨a.2, c.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨_, h1⟩, ⟨_, h1⟩ - G.q * ⟨_, h2⟩), ⟨⟨_, h2⟩, by simp⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change (G.e x).1 - G.q * (((G.e x).1 - (G.e x).2) / G.q) = (G.e x).2
      field_simp; ring
