-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.above_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:26:58.529482+00:00
-- url     : https://prove2.me/submissions/ad33f206-99e3-4825-aa22-c1a9973afaa8

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_95.hex_51.Thm_GlobalTheory_LvT_Built_UK_Corr_inc_iff
import Theorems.hex_53.hex_50.Thm_GlobalTheory_LvT_Built_UK_above_off
import Theorems.hex_03.hex_60.Thm_GlobalTheory_LvT_Built_UK_exists_pt
import Theorems.hex_1e.hex_f5.Thm_GlobalTheory_LvT_Built_UK_inc_iff
import Theorems.hex_cf.hex_26.Thm_Formalism_L2_NCov_exists_pt
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_76.hex_f4.Thm_GlobalTheory_LvT_inc_finite_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
namespace GlobalTheory.LvT.Built.UK
theorem _root_.solution (g : M.G) {b : (B.I.S i).β} (v : B.ch.A.vT) (d : (B.I.S i).D b) :
    {p₁ | M.Inc v (g • R.pt b d) p₁} = (fun d₁ => g • R.pt b d₁) '' {d₁ | Above (B.J.A i) b (B.pr v) d d₁} := by
  have hs := (inc_finite_stable D u _ i M v).2.1
  ext p₁
  constructor
  · intro h
    have h' := (hs g⁻¹ _ _).1 h
    rw [inv_smul_smul] at h'
    obtain ⟨d', ho, e⟩ := exists_pt R d h'.1
    rw [e] at h'
    exact ⟨d', (inc_iff R v ((sp.off b).symm ho)).1 h', by beta_reduce; rw [← e, smul_inv_smul]⟩
  · rintro ⟨d', h, rfl⟩
    exact (hs g _ _).1 ((inc_iff R v (above_off sp h)).2 h)
end GlobalTheory.LvT.Built.UK
