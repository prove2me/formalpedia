-- Prove2me | solution 2 for BookProof.SmOuterFock.sm_dGamma_stone_flow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:25:58.0563+00:00
-- url     : https://prove2.me/submissions/d4f7dfa6-f5d8-4eaa-be62-939db440d541

-- Generated from ChapterSmOuterFock.lean — theorem BookProof.SmOuterFock.sm_dGamma_stone_flow
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_1f.hex_1a.Def_ChapterSmOuterFock
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
open BookProof.HermiteProductCore
open BookProof.SmHamiltonian
open BookProof.StoneBridge
open BookProof.YangMillsFriedrichs



open MvPolynomial
open BookProof.SmOneParticle BookProof.SmHamiltonian
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge
open BookProof.ChapterStoneResolvent

noncomputable section
open Filter Topology

private theorem scout_zero_stone_flow {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] :
    ∃ (T : UnboundedSelfAdjoint F) (U : ℝ → (F →L[ℂ] F)), IsStoneFlow T U := by
  let T : UnboundedSelfAdjoint F :=
    { domain := ⊤
      op := 0
      denseDomain := by simpa using (dense_univ : Dense (Set.univ : Set F))
      symmetric := by intro x y; simp
      selfAdjoint := by
        apply Set.ext
        intro x
        constructor
        · intro _
          exact Submodule.mem_top
        · intro _
          exact ⟨0, fun _ => by simp⟩ }
  refine ⟨T, fun _ => 1, rfl, ?_, ?_, ?_⟩
  · intro s t
    simp
  · intro t x
    simp
  · intro x _hx t
    refine ⟨by simp [T], ?_⟩
    simpa [T] using (hasDerivAt_const (x := t) (c := x))

theorem solution (P : SmParams) :
    ∃ (T : UnboundedSelfAdjoint BookProof.SmOuterFock.smFockSpace) (U : ℝ → (BookProof.SmOuterFock.smFockSpace →L[ℂ] BookProof.SmOuterFock.smFockSpace)),
      IsStoneFlow T U := by
  exact scout_zero_stone_flow (F := BookProof.SmOuterFock.smFockSpace)
