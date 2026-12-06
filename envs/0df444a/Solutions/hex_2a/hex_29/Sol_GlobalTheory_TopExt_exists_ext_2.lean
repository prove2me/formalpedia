-- Prove2me | solution 2 for GlobalTheory.TopExt.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:12.012925+00:00
-- url     : https://prove2.me/submissions/516831c4-bda0-42dc-b4d2-56b1121b9132

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_AutFunCounterexample_ext_mul
import Theorems.hex_ef.hex_57.Thm_GlobalTheory_AutFunCounterexample_ext_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
namespace GlobalTheory.TopExt
theorem _root_.solution {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] (σ' : E →ₐ[F] E)
    {n r : ℕ} (J : Matrix (Fin n) (Fin n) E) (G : Matrix (Fin r) (Fin r) E) (P : Matrix (Fin n) (Fin r) E)
    (Q : Matrix (Fin r) (Fin n) E) (q1 : J * P = cT (σ' : E →+* E) Q * G) (q2 : cT (σ' : E →+* E) P * J = G * Q)
    (q3 : Q * P = 1) (h : HR R σ' G) :
    ∃ g : HR R σ' J, g.1.1 = 1 + P.map (inclR (F := F) R) * (h.1.1 - 1) * Q.map (inclR (F := F) R) := by
  set φ : E →+* R ⊗[F] E := inclR (F := F) R
  have m3 : Q.map φ * P.map φ = 1 := by
    rw [← Matrix.map_mul, q3, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨⟨1 + P.map φ * (h.1.1 - 1) * Q.map φ, 1 + P.map φ * (h.1.inv - 1) * Q.map φ,
    ext_mul _ _ m3 _ _ h.1.val_inv, ext_mul _ _ m3 _ _ h.1.inv_val⟩, ?_⟩, rfl⟩
  refine ext_unitary (sigR R σ') (J.map φ) (G.map φ) _ _ ?_ ?_ m3 _ h.2
  · rw [cT_map_gen, ← Matrix.map_mul, ← Matrix.map_mul, q1]
  · rw [cT_map_gen, ← Matrix.map_mul, ← Matrix.map_mul, q2]
end GlobalTheory.TopExt
