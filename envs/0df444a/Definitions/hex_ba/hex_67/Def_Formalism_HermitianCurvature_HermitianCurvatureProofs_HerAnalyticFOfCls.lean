-- Prove2me | Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:10:02.362049+00:00
-- url     : https://prove2.me/theorems/ba674ba6-2aad-4a16-8088-add6b45127cd
-- title:
--   Her Analytic FOf Cls
-- statement:
--   Definitions and structural lemmas for Her Analytic FOf Cls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerAnalyticFOfCls.lean

import Definitions.hex_e8.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairLevStarMul
import Definitions.hex_8f.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMemOfKappa
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Theorems.hex_b3.hex_a7.Thm_Formalism_FourierDecayAlt_P5_glue_last_level
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
section Gen
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
variable {𝒜 : StarSubalgebra ℂ A}
end Gen
section Lev
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
theorem intOn_of_last {μ : Measure (Mt k r)} {U : Submodule ℂ (RadSp k r z z' π π')}
    (hI : IntLevOn μ (Fin.last r) U) : IntOn μ U := by
  intro c hc Φ hΦ Ψ hΨ
  obtain ⟨h1, -⟩ := hI c hc Φ hΦ Ψ hΨ
  have h2 := h1 (Classical.arbitrary _)
  rwa [glue_last_level] at h2
end Lev
section Top
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
end Top
end Formalism.FourierDecayAlt.P5.HerA


