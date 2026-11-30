-- Prove2me | Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:20.626516+00:00
-- url     : https://prove2.me/theorems/7c5bb693-9cb3-598f-8ca2-e7745bf0c83b
-- title:
--   Cp Reg Ph Reg Of Nonneg
-- statement:
--   Definitions and structural lemmas for Cp Reg Ph Reg Of Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean

import Mathlib
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
import Theorems.hex_65.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cuspWeight_gauss_0ce6fe17e050
import Theorems.hex_17.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_phMu_line_520237ac3205
import Theorems.hex_86.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpCutoff_a04a19ea4f96
import Theorems.hex_d9.hex_5f.Thm_ReciprocityTheory_AnForm_A_mollifierInhabit_thm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData BoundedPshData)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Ties
variable {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)}
structure LogLogRegularisationSetting.IsTied {A : HermLine ι} (S : LogLogRegularisationSetting M Xo A) : Prop where
  e1_tendsto_zero : Tendsto S.e1 (𝓝[>] 0) (𝓝 0)
  K_tendsto : Tendsto S.K (𝓝[>] 0) atTop
  K_ge : ∀ᶠ t in 𝓝[>] 0, S.R.Clog * Real.log (Real.log t⁻¹) ≤ S.K t
  compare : ∀ᶠ t in 𝓝[>] 0, ∀ j k : Fin S.R.N, ∀ x ∈ S.R.mid j ∩ S.R.mid k,
    |S.R.phReg S.ρ (S.K t) t j x - S.R.phReg S.ρ (S.K t) t k x| ≤ S.e1 t
structure BoundedRegularisationSetting.IsTied {a : K → ℤ} {w : ((Σ k, ι k) → ℂ) → ℝ} (S : BoundedRegularisationSetting M Xo a w) : Prop where
  e1_tendsto_zero : Tendsto S.e1 (𝓝[>] 0) (𝓝 0)
  compare : ∀ᶠ t in 𝓝[>] 0, ∀ j k : Fin S.B.N, ∀ x ∈ S.B.mid j ∩ S.B.mid k,
    |S.B.phReg S.ρ t j x - S.B.phReg S.ρ t k x| ≤ S.e1 t
end Ties
open Classical in

def smoothRepConj (P : Ideal (MRing ι)) (A : HermLine ι) : HermLine ι :=
  if h : ∃ A' : HermLine ι, A'.a = A.a ∧ IsSmoothHerm A' ∧ IsConjInvariantH A' ∧ ∀ z ∈ mcPts P, A'.h z = A.h z then
    h.choose
  else smoothRep P A
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E}
section Numbers
variable (H : HodgeData D)
def cuspCorr {O abelian₂ : Type} [CommRing O] [AddCommGroup abelian₂] [Module O abelian₂] (Cd : CuspData D O abelian₂)
    (z : (Σ k, ι k) → ℂ) : ℝ :=
  phMu H z + Cd.cuspWeight z / 2
variable {w : ((Σ k, ι k) → ℂ) → ℝ}
def MUc {M : XModel D} (S : BoundedRegularisationSetting M D.Xo H.aMu w) (B p q : ℕ) (t' : ℝ) : HermLine ι :=
  smoothRepConj (mCoordIdeal D.y)
    (hermOfFun ι ((q : ℤ) • muTwDeg H B + (p : ℤ) • D.a') fun z =>
      (S.ref.h z * Real.exp (S.bregWeight t' (M.proj z))) ^ q *
        (∏ p' ∈ D.SB B, D.vertFactor p' z) ^ q * D.A'.h z ^ p)
def topMUc {M : XModel D} (S : BoundedRegularisationSetting M D.Xo H.aMu w) (B p q : ℕ) (t' : ℝ) : ℝ :=
  II K ι (mCoordIdeal D.y) (D.n + 1) (fun _ => MUc H S B p q t') / (q : ℝ) ^ (D.n + 1)
def geomDegMUc {M : XModel D} (S : BoundedRegularisationSetting M D.Xo H.aMu w) (B p q : ℕ) (t' : ℝ) : ℝ :=
  geomDeg (mCoordIdeal D.y) (MUc H S B p q t') D.n / (q : ℝ) ^ D.n
def htMUc {M : XModel D} (S : BoundedRegularisationSetting M D.Xo H.aMu w) (B p q : ℕ) (t' : ℝ) (W : Ideal (MRing ι)) : ℝ :=
  II K ι W 1 ![MUc H S B p q t'] / ((q : ℝ) * degC W)
end Numbers
namespace Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
def lineRegT : LogLogRegularisationSetting lineModel (lineData II hII).Xo (muLine (lineHodge II hII)) :=
  { lineReg II hII with K := fun t => t⁻¹ }
def lineBRegC : BoundedRegularisationSetting lineModel (lineData II hII).Xo
    (lineHodge II hII).aMu (cuspCorr (lineHodge II hII) (gaussCusp II hII)) where
  ref := refOne
  ref_deg := rfl
  ref_smooth := refOne_smooth
  B := cpBounded
  th_ref x y _ := th_ref_line x y
  ph_eq z hz := by
    show (0 : ℝ) = _
    rw [cuspCorr, phMu_line (mem_mcPts_line.1 hz.2), cuspWeight_gauss, refOne_h, Real.log_one]
    ring
  ρ := (ReciprocityTheory.AnForm.A.mollifierInhabit_thm 1).some
  η := cpEta
  Cη := cpCutoff.choose
  cutoff := cpCutoff.choose_spec
  e1 t := t
  e1_ge _ _ := le_rfl
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


