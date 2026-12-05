-- Prove2me | solution 1 for GlobalTheory.SeamTransport.mem_La
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:05.411481+00:00
-- url     : https://prove2.me/submissions/bc53fa20-c474-4ae7-976a-305176b77c63

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_ac.hex_9f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ZeroDimA
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespond
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_SeamTransport_matE_mem_RL
import Theorems.hex_88.hex_bf.Thm_GlobalTheory_SeamTransport_pt_matE
import Theorems.hex_3b.hex_02.Thm_GlobalTheory_ThetaLatImage_La_sub
import Theorems.hex_99.hex_fa.Thm_GlobalTheory_ThetaLatImage_pt_mem_La
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory.IdealTransport GlobalTheory.ThetaLatImage
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SeamTransport
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
theorem solution (hs : s.Ok) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (z : TaylorLogMetric.VC D a b) :
    z ∈ TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) (s.lat N) (s.lat N') ↔
      (fun τ => z (s.iT τ)) ∈ LamC (X.embC s.σ₀) δ (ambOf s B χ cD).AA N N' := by
  constructor
  · intro hz
    obtain ⟨A, hA, rfl⟩ := La_sub hz
    obtain ⟨A, rfl⟩ := (matE s a b).surjective A
    exact ⟨A, (matE_mem_RL s B χ cD N N' A).1 hA, funext fun τ => (pt_matE s hs A τ).symm⟩
  · rintro ⟨A, hA, e⟩
    have hz : z = StandardLatticesGL3.pt D (TaylorLogMetric.tor0 D cc δ) δ (matE s a b A) := by
      funext τ
      obtain ⟨τ, rfl⟩ := s.iT.surjective τ
      rw [pt_matE s hs, e]
    rw [hz]
    simpa using pt_mem_La (δ := δ) ((matE_mem_RL s B χ cD N N' A).2 hA) 1
