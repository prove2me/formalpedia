-- Prove2me | Definitions.hex_0f.hex_64.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LeviRedDef
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_LeviRedDef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:27.797965+00:00
-- url     : https://prove2.me/theorems/0f641e5d-f117-5058-94de-9181bfbb6bfa
-- title:
--   Levi Red Def
-- statement:
--   Definitions and structural lemmas for Levi Red Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LeviRedDef.lean

import Mathlib
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementActsOnFrameColumns
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_dd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisWittFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
namespace GlobalTheory.LeviRed
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def rE (s : ℝ) : AF F ⊗[F] E := algebraMap (AF F) (AF F ⊗[F] E) (GlobalTheory.TorusTheta.infScale F s)
def dM {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E) := diagonal fun i => rE F E (a i)
def nxt {r : ℕ} (t : Fin r → ℝ) (i : Fin r) : ℝ := if h : i.val + 1 < r then t ⟨i.val + 1, h⟩ else 1
def extT (n : ℕ) {r : ℕ} (t : Fin r → ℝ) (i : Fin n) : ℝ :=
  if h : i.val < r then t ⟨i.val, h⟩ else if h' : i.rev.val < r then (t ⟨i.rev.val, h'⟩)⁻¹ else 1
def lev (n : ℕ) {r : ℕ} (S : Finset (Fin r)) : Fin n → ℝ :=
  extT n fun i => Real.exp (GlobalTheory.StdPar.stepSum S (fun _ => 1) i)
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
variable {F E} (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def crd (B : GL (Fin n) E) (g : GAd σ J) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E) :=
  adMat F (B⁻¹).1 * (matHom _ σ J g).1 * adMat F B.1
end GlobalTheory.LeviRed


