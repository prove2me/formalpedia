-- Prove2me | Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:07:42.489385+00:00
-- url     : https://prove2.me/theorems/46dae6e9-8b99-5eeb-91f5-24c43bae46ac
-- title:
--   Eis Cells Defs
-- statement:
--   Definitions and structural lemmas for Eis Cells Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/WeilSiegelTheta/EisCellsDefs.lean

import Definitions.hex_95.hex_3f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_ThetaOrbits
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.StdUnn
section Field
variable {K : Type} [Field K]
def cT (σ : K →+* K) {a b : ℕ} (x : Matrix (Fin a) (Fin b) K) : Matrix (Fin b) (Fin a) K := (x.map σ).transpose
def Jm (K : Type) [Field K] (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) K := blk4 0 1 (-1) 0
def IsUnitary (σ : K →+* K) {N : ℕ} (J g : Matrix (Fin N) (Fin N) K) : Prop := cT σ g * J * g = J
def IsSiegelP {n : ℕ} (g : Matrix (Fin (n + n)) (Fin (n + n)) K) : Prop :=
  ∀ i j : Fin n, g (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0
def eId (K : Type) [Field K] (n r : ℕ) : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => if (i : ℕ) < r then 1 else 0
def wr (K : Type) [Field K] (n r : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) K :=
  blk4 (1 - eId K n r) (eId K n r) (-eId K n r) (1 - eId K n r)
def nB {n : ℕ} (b : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + n)) (Fin (n + n)) K := blk4 1 b 0 1
def mA (σ : K →+* K) {n : ℕ} (a : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + n)) (Fin (n + n)) K :=
  blk4 a 0 0 (cT σ a)⁻¹
def extB {n r : ℕ} (b : Matrix (Fin r) (Fin r) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if h : (i : ℕ) < r ∧ (j : ℕ) < r then b ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
def IsCompl {n r : ℕ} (c : Matrix (Fin r) (Fin n) K) (a : Matrix (Fin n) (Fin n) K) : Prop :=
  IsUnit a.det ∧ ∀ (i : Fin n) (hi : (i : ℕ) < r), a i = c ⟨i, hi⟩
def repMat (σ : K →+* K) {n r : ℕ} (b : Matrix (Fin r) (Fin r) K) (a : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + n)) (Fin (n + n)) K :=
  wr K n r * nB (extB b) * mA σ a
end Field
def Bruhat : Prop :=
  ∀ (K : Type) [Field K] (σ : K →+* K), (∀ x, σ (σ x) = x) → (2 : K) ≠ 0 → ∀ n : ℕ,
  ∀ c : ∀ U : Submodule K (Fin n → K), Matrix (Fin (Module.finrank K U)) (Fin n) K,
    (∀ U, LinearIndependent K (c U) ∧ Submodule.span K (Set.range (c U)) = U) →
  ∀ a : ∀ U : Submodule K (Fin n → K), Matrix (Fin n) (Fin n) K, (∀ U, IsCompl (c U) (a U)) →
    (∀ (U : Submodule K (Fin n → K)) (b : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) K), cT σ b = b →
      IsUnit (repMat σ b (a U)).det ∧ IsUnitary σ (Jm K n) (repMat σ b (a U))) ∧
    ∀ g : Matrix (Fin (n + n)) (Fin (n + n)) K, IsUnit g.det → IsUnitary σ (Jm K n) g →
      ∃! q : (Σ U : Submodule K (Fin n → K), {b : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) K // cT σ b = b}),
        IsSiegelP (g * (repMat σ q.2.1 (a q.1))⁻¹)
def RatPts : Prop :=
  ∀ (D : D7) (n : ℕ),
    (∀ γ ∈ GF D n, ∃ g : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E, IsUnit g.det ∧
      IsUnitary (D.sp.cm.sig : D.host.E →+* D.host.E) (Jst D n) g ∧ mat γ = g.map (incA D)) ∧
    (∀ g : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E, IsUnit g.det →
      IsUnitary (D.sp.cm.sig : D.host.E →+* D.host.E) (Jst D n) g → ∃ γ ∈ GF D n, mat γ = g.map (incA D)) ∧
    (∀ γ ∈ GF D n, ∀ g : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E, mat γ = g.map (incA D) →
      (γ ∈ P D n ↔ IsSiegelP g))
def PInv : Prop :=
  ∀ (D : D7) (n : ℕ) (V : HSp D) ψ χ θ μ ω, HidaSetting D n V ψ χ θ μ ω →
  ∀ Φ : schwartzA θ V.rank n, LeftInv (P D n ⊓ GF D n) (fun γ => (ω γ Φ).1 0)
def ThetaInv : Prop :=
  ∀ (D : D7) (n : ℕ) (V : HSp D) ψ χ θ μ ω, HidaSetting D n V ψ χ θ μ ω →
  ∀ Φ : schwartzA θ V.rank n, ∀ γ ∈ GF D n,
    ∑' ξ : Matrix (Fin V.rank) (Fin n) D.host.E, (ω γ Φ).1 (ξ.map (incA D)) =
      ∑' ξ : Matrix (Fin V.rank) (Fin n) D.host.E, Φ.1 (ξ.map (incA D))
def Term : Prop :=
  ∀ (D : D7) (n : ℕ) (V : HSp D) ψ χ θ μ ω, HidaSetting D n V ψ χ θ μ ω →
  ∀ Φ : schwartzA θ V.rank n, ∀ (r : ℕ) (μr : Measure (Mx D V.rank r)), (∃ 𝓕, IsCovolOne (ratMx D V.rank r) μr 𝓕) →
  ∀ (c : Matrix (Fin r) (Fin n) D.host.E) (a : Matrix (Fin n) (Fin n) D.host.E), IsCompl c a →
  ∀ b : HermE D r, ∀ γ ∈ GF D n, mat γ = (repMat (D.sp.cm.sig : D.host.E →+* D.host.E) b.1 a).map (incA D) →
    (ω γ Φ).1 0 = J ψ V μr (pull c Φ.1) b
end PositivityTheory.GramSchwartzFunctions.EC


