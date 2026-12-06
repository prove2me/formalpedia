-- Prove2me | Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:38:43.664584+00:00
-- url     : https://prove2.me/theorems/cfe23145-50da-5600-a46e-2be8099e65d7
-- title:
--   Maj INonneg
-- statement:
--   Definitions and structural lemmas for Maj INonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajINonneg.lean

import Mathlib
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
namespace GlobalTheory.ThKTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F) in

def tAd (s : ℝ) : AF F := 1 + realAd F (s - 1)
def blkScale {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (blk : Fin q → Finset κ) (s : Fin q → ℝ) (z : κ → AF F) : κ → AF F :=
  fun j => (∏ i, if j ∈ blk i then tAd F (s i) else 1) * z j
def IsFrameCo (σ : E →ₐ[F] E) {n d q : ℕ} (J : Matrix (Fin n) (Fin n) E) (JW : Matrix (Fin d) (Fin d) E)
    (x y : Fin q → Fin n → E) (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J) (incM F JW)) (Fin n × Fin d))
    (blk : Fin q → Finset (Fin n × Fin d)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (blk i) (blk j)) ∧
  ∀ (t : Fin q → ℝ) (a : UA σ J), (∀ i, 0 < t i) → IsTorusU x y t a → ∀ z : Fin n × Fin d → AF F,
    co.e (mat a * co.e.symm (z, 0)) = (blkScale blk (fun i => (t i)⁻¹) z, 0) ∧
    co.e (mat a * co.e.symm (0, z)) = (0, blkScale blk t z)
def majW {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (blk : Fin q → Finset κ) (A N : ℕ) (t : Fin q → ℝ) (ξ : κ → F) : ℝ :=
  (∏ i, t i) ^ A * ((∏ i, (1 + t i * ∑ j ∈ blk i, ∑ w : InfinitePlace F, w (ξ j)) ^ N) *
    (1 + ∑ j, ∑ w : InfinitePlace F, w (ξ j)) ^ N)⁻¹
open Classical in

def majI {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (blk : Fin q → Finset κ) (A N m : ℕ) (t : Fin q → ℝ) (ξ : κ → F) : ℝ :=
  if ∀ j, IsIntegral ℤ ((m : F) * ξ j) then majW blk A N t ξ else 0
open Classical in

def latG {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (blk : Fin q → Finset κ) (A N m : ℕ) (t : Fin q → ℝ) (ξ : κ → F) : ℝ :=
  if ∀ i, ∃ j ∈ blk i, ξ j ≠ 0 then majI blk A N m t ξ else 0
end GlobalTheory.ThKTorus


