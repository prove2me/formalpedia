-- Prove2me | Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:50.597474+00:00
-- url     : https://prove2.me/theorems/f9fb0535-6515-5add-8c51-2dd10d7df4a9
-- title:
--   Disjoint Line Mid
-- statement:
--   Definitions and structural lemmas for Disjoint Line Mid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DisjointLineMid.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ConeSmallSer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
def StabLn (x : Fin n → E) (g : UA σ J) : Prop :=
  ∃ l : (AE F E)ˣ, mat g *ᵥ incV F x = l.1 • incV F x
def OrthLn (x : Fin n → E) (g : UA σ J) : Prop :=
  (mat g⁻¹ *ᵥ incV F x) ⬝ᵥ (incM F J *ᵥ fun i => cA σ (incV F x i)) = 0
def lineSet (x : Fin n → E) (T : Set (UA σ J)) : Set (UA σ J) := {t | t ∈ T ∧ StabLn x t}
def midSet (x : Fin n → E) (T : Set (UA σ J)) : Set (UA σ J) := {t | t ∈ T ∧ ¬ StabLn x t ∧ OrthLn x t}
def bigSet (x : Fin n → E) (T : Set (UA σ J)) : Set (UA σ J) := {t | t ∈ T ∧ ¬ StabLn x t ∧ ¬ OrthLn x t}
def partSum (f : UA σ J → ℂ) (S : Set (UA σ J)) (h : UA σ J) : ℂ := ∑' t : S, f (t.1 * h)
end GlobalTheory.ConeSmallSer
end


