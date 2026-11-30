-- Prove2me | Definitions.hex_14.hex_e5.Def_MarkovScatteringCharged_ChargedSpectrumPhysicalProbe
-- name    : MarkovScatteringCharged_ChargedSpectrumPhysicalProbe
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:53:01.785952+00:00
-- url     : https://prove2.me/theorems/14e57493-f292-503d-91d7-dfc11999cdfb
-- title:
--   Shared-site coefficient context · ChargedSpectrumPhysicalProbe
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ChargedSpectrumPhysicalProbe.lean

import Definitions.hex_f0.hex_77.Def_MarkovScatteringCharged_ChargedSpectrumNeutralProbe
import Mathlib.Data.Real.Sqrt

/-! A common high-energy real Lorentzian scattering configuration for the
four-point inverse probe. The two planar virtualities are s and -s/2. -/

namespace MarkovScattering.ChargedSpectrum.Sites

noncomputable section

/-- Time, and two spatial momentum coordinates. All four external
momenta below are future pointing before the outgoing signs are inserted. -/
abbrev Momentum := ℝ × (ℝ × ℝ)

def lorentzSquare (p : Momentum) : ℝ := p.1^2 - p.2.1^2 - p.2.2^2

/-- The external squared masses in the ordered word are a,b,c,d. The
all-incoming word is (p₁,p₂,-p₃,-p₄), so the two planar squares are the
incoming pair's s and the crossed t=(p₂-p₃)². -/
def PhysicalProbe (a b c d s t : ℝ) : Prop :=
  ∃ p₁ p₂ p₃ p₄ : Momentum,
    0 < p₁.1 ∧ 0 < p₂.1 ∧ 0 < p₃.1 ∧ 0 < p₄.1 ∧
    lorentzSquare p₁ = a ∧ lorentzSquare p₂ = b ∧
    lorentzSquare p₃ = c ∧ lorentzSquare p₄ = d ∧
    p₁ + p₂ = (Real.sqrt s,0,0) ∧ p₃ + p₄ = (Real.sqrt s,0,0) ∧
    lorentzSquare (p₁+p₂) = s ∧ lorentzSquare (p₂-p₃) = t

set_option maxHeartbeats 1400000 in
private theorem normalizedCOM (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ 1/100) (hb' : b ≤ 1/100) (hc' : c ≤ 1/100) (hd' : d ≤ 1/100) :
    PhysicalProbe a b c d 1 (-1/2) := by
  let E₂ := (1+b-a)/2
  let E₃ := (1+c-d)/2
  let p := Real.sqrt (E₂^2-b)
  let q := Real.sqrt (E₃^2-c)
  have hE₂ : 49/100 ≤ E₂ ∧ E₂ ≤ 51/100 := by dsimp [E₂]; constructor <;> linarith
  have hE₃ : 49/100 ≤ E₃ ∧ E₃ ≤ 51/100 := by dsimp [E₃]; constructor <;> linarith
  have hp0 : (45/100)^2 ≤ E₂^2-b := by
    have hh := mul_self_le_mul_self (by positivity : 0 ≤ (49:ℝ)/100) hE₂.1
    nlinarith
  have hq0 : (45/100)^2 ≤ E₃^2-c := by
    have hh := mul_self_le_mul_self (by positivity : 0 ≤ (49:ℝ)/100) hE₃.1
    nlinarith
  have hp : p^2 = E₂^2-b := Real.sq_sqrt (by linarith : 0 ≤ E₂^2-b)
  have hq : q^2 = E₃^2-c := Real.sq_sqrt (by linarith : 0 ≤ E₃^2-c)
  have hp' : 45/100 ≤ p := (Real.le_sqrt (by positivity) (by linarith)).2 hp0
  have hq' : 45/100 ≤ q := (Real.le_sqrt (by positivity) (by linarith)).2 hq0
  have hprod : (45/100)*(45/100) ≤ p*q :=
    mul_le_mul hp' hq' (by positivity) (by linarith)
  have hD : 0 < 2*p*q := by nlinarith
  let N := -1/2 - b - c + 2*E₂*E₃
  have hlo : -(2*p*q) ≤ N := by
    have hh := mul_le_mul hE₂.1 hE₃.1 (by positivity : 0 ≤ (49:ℝ)/100)
      (by linarith : 0 ≤ E₂)
    dsimp [N]
    nlinarith
  have hhi : N ≤ 2*p*q := by
    have hh := mul_le_mul hE₂.2 hE₃.2 (by linarith : 0 ≤ E₃) (by positivity : 0 ≤ (51:ℝ)/100)
    dsimp [N]
    nlinarith
  let x := N/(2*p*q)
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    dsimp [x]
    constructor
    · exact (le_div_iff₀ hD).2 (by linarith)
    · exact (div_le_iff₀ hD).2 (by linarith)
  have hrad : 0 ≤ 1-x^2 := by
    have h := mul_nonneg (show 0 ≤ 1-x by linarith [hx.2])
      (show 0 ≤ 1+x by linarith [hx.1])
    nlinarith
  let y := Real.sqrt (1-x^2)
  have hy : y^2 = 1-x^2 := Real.sq_sqrt hrad
  have hxN : x * (2*p*q) = N := div_mul_cancel₀ _ hD.ne'
  refine ⟨(1-E₂,-p,0),(E₂,p,0),(E₃,q*x,q*y),(1-E₃,-(q*x),-(q*y)),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact sub_pos.mpr (by linarith [hE₂.2])
  · linarith [hE₂.1]
  · linarith [hE₃.1]
  · exact sub_pos.mpr (by linarith [hE₃.2])
  · simp only [lorentzSquare]
    rw [neg_sq,hp]
    dsimp [E₂]
    ring
  · simp only [lorentzSquare,zero_pow (by decide : 2 ≠ 0),sub_zero]
    linarith
  · simp only [lorentzSquare,mul_pow]
    rw [hy,hq]
    ring
  · simp only [lorentzSquare,neg_sq,mul_pow]
    rw [hy,hq]
    dsimp [E₃]
    ring
  · simp [Real.sqrt_one]
  · simp [Real.sqrt_one]
  · simp [lorentzSquare]
  · change (E₂-E₃)^2-(p-q*x)^2-(0-q*y)^2 = -1/2
    rw [zero_sub,neg_sq,mul_pow,hy]
    have hsum : (E₂-E₃)^2-(p-q*x)^2-q^2*(1-x^2) =
        (E₂^2-p^2)+(E₃^2-q^2)-2*E₂*E₃+x*(2*p*q) := by ring
    rw [hsum,hxN,hp,hq]
    dsimp [N]
    ring

private def dilate (e : ℝ) (p : Momentum) : Momentum := (e*p.1,e*p.2.1,e*p.2.2)

private theorem lorentzSquare_dilate (e : ℝ) (p : Momentum) :
    lorentzSquare (dilate e p) = e^2 * lorentzSquare p := by
  simp only [lorentzSquare,dilate]
  ring

/-- For any four nonnegative squared masses at most one percent of s,
real COM four-momenta realize the same crossed target t=-s/2. -/
theorem physicalProbe_high_energy (a b c d s : ℝ) (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ s/100) (hb' : b ≤ s/100) (hc' : c ≤ s/100) (hd' : d ≤ s/100) :
    PhysicalProbe a b c d s (-s/2) := by
  have he (m : ℝ) (hm : m ≤ s/100) : m/s ≤ 1/100 :=
    (div_le_iff₀ hs).2 (by linarith)
  obtain ⟨p₁,p₂,p₃,p₄,h₁,h₂,h₃,h₄,hm₁,hm₂,hm₃,hm₄,hs₁,hs₂,hs₃,ht⟩ :=
    normalizedCOM (a/s) (b/s) (c/s) (d/s) (div_nonneg ha hs.le) (div_nonneg hb hs.le)
      (div_nonneg hc hs.le) (div_nonneg hd hs.le) (he a ha') (he b hb') (he c hc') (he d hd')
  let E := Real.sqrt s
  have hE : 0 < E := Real.sqrt_pos.2 hs
  have hE2 : E^2 = s := Real.sq_sqrt hs.le
  have hadd (x y : Momentum) : dilate E x + dilate E y = dilate E (x+y) := by
    simp [dilate,mul_add]
  have hsub (x y : Momentum) : dilate E x - dilate E y = dilate E (x-y) := by
    simp [dilate,mul_sub]
  refine ⟨dilate E p₁,dilate E p₂,dilate E p₃,dilate E p₄,
    mul_pos hE h₁,mul_pos hE h₂,mul_pos hE h₃,mul_pos hE h₄,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [lorentzSquare_dilate,hE2,hm₁,mul_div_cancel₀ _ hs.ne']
  · rw [lorentzSquare_dilate,hE2,hm₂,mul_div_cancel₀ _ hs.ne']
  · rw [lorentzSquare_dilate,hE2,hm₃,mul_div_cancel₀ _ hs.ne']
  · rw [lorentzSquare_dilate,hE2,hm₄,mul_div_cancel₀ _ hs.ne']
  · rw [hadd,hs₁]
    simp [dilate,E]
  · rw [hadd,hs₂]
    simp [dilate,E]
  · rw [hadd,lorentzSquare_dilate,hE2,hs₃,mul_one]
  · rw [hsub,lorentzSquare_dilate,hE2,ht]
    ring

section Uniform

variable {A : Type*} [Fintype A]

/-- A common squared COM energy for all four-point probes on a finite
mass spectrum, including the directly prepared neutral mode. -/
def commonPhysicalEnergy (mass : A → ℝ) (middle : ℝ) : ℝ :=
  100*(1+max middle 0+∑ a, max (mass a) 0)

theorem commonPhysicalEnergy_pos (mass : A → ℝ) (middle : ℝ) :
    0 < commonPhysicalEnergy mass middle := by
  have h : 0 ≤ ∑ a, max (mass a) 0 :=
    Finset.sum_nonneg (fun a _ => le_max_right (mass a) 0)
  unfold commonPhysicalEnergy
  linarith [le_max_right middle 0]

theorem mass_le_commonPhysicalEnergy (mass : A → ℝ) (middle : ℝ) (a : A) :
    mass a ≤ commonPhysicalEnergy mass middle / 100 := by
  have h : max (mass a) 0 ≤ ∑ b, max (mass b) 0 :=
    Finset.single_le_sum (fun b _ => le_max_right (mass b) 0) (Finset.mem_univ a)
  unfold commonPhysicalEnergy
  linarith [le_max_right middle 0,le_max_left (mass a) 0]

theorem middle_le_commonPhysicalEnergy (mass : A → ℝ) (middle : ℝ) :
    middle ≤ commonPhysicalEnergy mass middle / 100 := by
  have h : 0 ≤ ∑ a, max (mass a) 0 :=
    Finset.sum_nonneg (fun a _ => le_max_right (mass a) 0)
  unfold commonPhysicalEnergy
  linarith [le_max_left middle 0]

end Uniform

def physicalProbeDatum (s : ℝ) (I : Finset (Fin 2)) : ℝ :=
  if I = {0} then s else -s/2

theorem physicalProbeWeight_ne_zero {A : Type*} (mass : A → ℝ) (s : ℝ) (b c : A)
    (hs : 0 < s) (hb : mass b ≤ s/100) (hc : mass c ≤ s/100)
    (hcn : 0 ≤ mass c) :
    probeWeight mass (physicalProbeDatum s) b c ≠ 0 := by
  have hBt : ¬ ({1} : Finset (Fin 2)) = {0} := by decide
  simp only [probeWeight,physicalProbeDatum,if_true,if_neg hBt,← Complex.ofReal_inv,
    ← Complex.ofReal_add,Complex.ofReal_ne_zero]
  have h₁ : s-mass b ≠ 0 := by linarith
  have h₂ : -s/2-mass c ≠ 0 := by linarith
  rw [inv_add_inv h₁ h₂]
  exact div_ne_zero (by linarith) (mul_ne_zero h₁ h₂)

section Frame

open Matrix

variable {A : Type*} [Fintype A] [DecidableEq A] {P : Matrix A A ℂ}

/-- The constant site preparation has squared mass offset when the
transition preserves constants. It is therefore a single mass-shell
preparation even if the gain-one eigenspace is degenerate. -/
theorem neutral_preparation_on_shell (offset scale : ℝ)
    (row : ∀ x, ∑ y, P x y = 1) :
    kinetic P offset scale offset *ᵥ (fun _ => (1 : ℂ)) = 0 := by
  have h : P *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext x
    simpa [Matrix.mulVec,dotProduct] using row x
  simp [kinetic,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.neg_mulVec,h]

/-- The external spectral mode lies on its measured scalar mass shell. -/
theorem Frame.spectral_preparation_on_shell (F : Frame P) (offset scale : ℝ) (a : A) :
    kinetic P offset scale (F.mass offset scale a) *ᵥ F.synth.col a = 0 := by
  rw [← Matrix.mulVec_single_one F.synth a,kinetic_in_frame F,Matrix.mulVec_mulVec,
    mul_assoc _ F.analyze F.synth,F.analyze_synth,mul_one,← Matrix.mulVec_mulVec,
    Matrix.diagonal_mulVec_single]
  simp [Frame.denominator]

/-- For every choice of frame modes, the same fixed s and t are physically
realizable. The measured complex array still recovers the cubic tensor
since its two real Lorentzian propagators do not cancel. -/
theorem Frame.physical_neutral_probe (F : Frame P) (offset scale : ℝ)
    (hmid : 0 ≤ offset) (hmass : ∀ a, 0 ≤ F.mass offset scale a) (a b c : A) :
    let mass := F.mass offset scale
    let s := commonPhysicalEnergy mass offset
    let X := physicalProbeDatum s
    PhysicalProbe (mass b) offset (mass c) (mass a) s (-s/2) ∧
      probeWeight mass X b c ≠ 0 ∧
      SpeciesTree.observe (F.speciesData offset scale X (F.neutralPreparation b c)) Finset.univ 0 a /
        probeWeight mass X b c = F.fusion a b c := by
  let mass := F.mass offset scale
  let s := commonPhysicalEnergy mass offset
  have hs : 0 < s := commonPhysicalEnergy_pos mass offset
  have ha : ∀ u, mass u ≤ s/100 := mass_le_commonPhysicalEnergy mass offset
  have hm : offset ≤ s/100 := middle_le_commonPhysicalEnergy mass offset
  have hW := physicalProbeWeight_ne_zero mass s b c hs (ha b) (ha c) (hmass c)
  exact ⟨physicalProbe_high_energy _ _ _ _ s hs (hmass b) hmid (hmass c) (hmass a)
      (ha b) hm (ha c) (ha a),hW,fusion_eq_probed F offset scale _ a b c hW⟩

end Frame

end
end MarkovScattering.ChargedSpectrum.Sites


