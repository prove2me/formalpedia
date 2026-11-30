-- Prove2me | Definitions.hex_23.hex_41.Def_MarkovScatteringCharged_ChargedSpectrumSites
-- name    : MarkovScatteringCharged_ChargedSpectrumSites
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:52:10.836934+00:00
-- url     : https://prove2.me/theorems/2341ada7-5785-54c8-b1f9-50e1c4929758
-- title:
--   Shared-site coefficient context · ChargedSpectrumSites
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ChargedSpectrumSites.lean

import Definitions.hex_05.hex_e9.Def_MarkovScatteringCharged_ChargedSpectrumFrame
import Definitions.hex_06.hex_4e.Def_MarkovScatteringCharged_SpeciesTreeMarkov

/-! All ordered cubic trees for a finite transition matrix. In the site
basis the kinetic matrix is built directly from the walk and the only
interaction is pointwise multiplication at a shared site. -/
namespace MarkovScattering.ChargedSpectrum.Sites
noncomputable section
open Matrix WordPlanarTrees
variable {A : Type*} [Fintype A] [DecidableEq A] {P : Matrix A A ℂ} (F : Frame P) {m : ℕ}

open Frame

def Frame.mass (offset scale : ℝ) (a : A) := offset + scale * (1-F.gain a)

def Frame.denominator (offset scale s : ℝ) (a : A) : ℂ := ((s-F.mass offset scale a : ℝ) : ℂ)

/-- In the original site basis this operator depends only on the transition
matrix, the calibrated scale and offset, and one kinematic virtuality. -/
def kinetic (P : Matrix A A ℂ) (offset scale s : ℝ) : Matrix A A ℂ :=
  ((s-offset-scale : ℝ) : ℂ) • 1 + (scale : ℂ) • P

def Frame.green (offset scale s : ℝ) : Matrix A A ℂ :=
  F.synth * diagonal (fun a => (F.denominator offset scale s a)⁻¹) * F.analyze

theorem kinetic_in_frame (offset scale s : ℝ) : kinetic P offset scale s =
    F.synth * diagonal (F.denominator offset scale s) * F.analyze := by
  have hd : diagonal (F.denominator offset scale s) =
      ((s-offset-scale : ℝ) : ℂ) • (1 : Matrix A A ℂ) +
      (scale : ℂ) • diagonal (fun a => (F.gain a : ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [denominator,mass]
      ring
    · simp [h]
  rw [hd,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,mul_one,F.synth_analyze,← F.kernel_eq,kinetic]

/-- Invert the actual location-space matrix without supplying a propagator. -/
theorem inv_kinetic (offset scale s : ℝ) (h : ∀ a, F.denominator offset scale s a ≠ 0) :
    (kinetic P offset scale s)⁻¹ = F.green offset scale s := by
  apply Matrix.inv_eq_right_inv
  rw [kinetic_in_frame F,green]
  let D := diagonal (F.denominator offset scale s)
  let E := diagonal (fun a => (F.denominator offset scale s a)⁻¹)
  have he : D * E = 1 := by
    rw [show D * E = diagonal (fun a => F.denominator offset scale s a * (F.denominator offset scale s a)⁻¹)
      from diagonal_mul_diagonal _ _]
    simp [h,diagonal_one]
  calc
    (F.synth*D*F.analyze)*(F.synth*E*F.analyze) =
        F.synth*(D*(F.analyze*F.synth)*E)*F.analyze := by simp only [mul_assoc]
    _ = 1 := by rw [F.analyze_synth,mul_one,he,mul_one,F.synth_analyze]

def Frame.fusion (a b c : A) : ℂ := ∑ x, F.analyze a x * (F.synth x b * F.synth x c)

theorem fuse (u v : A → ℂ) (a : A) :
    (∑ b, ∑ c, F.fusion a b c * u b * v c) =
      (F.analyze *ᵥ ((F.synth *ᵥ u) * (F.synth *ᵥ v))) a := by
  let f (b c x : A) := F.analyze a x * ((F.synth x b*u b)*(F.synth x c*v c))
  calc
    _ = ∑ b, ∑ c, ∑ x, f b c x := by
      simp only [fusion,Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun x _ => by dsimp [f]; ring
    _ = ∑ b, ∑ x, ∑ c, f b c x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ c, f b c x := Finset.sum_comm
    _ = _ := by
      simp only [mulVec,dotProduct,Pi.mul_apply,Finset.mul_sum,Finset.sum_mul,f]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The vertex and all propagator entries follow from one coordinate frame.
The external site preparations may be arbitrary complex functions. -/
def Frame.speciesData (offset scale : ℝ) (X : Finset (Fin m) → ℝ) (ext : ℕ → A → ℂ) :
    SpeciesTree.LocalData m A where
  external i := F.analyze *ᵥ ext i
  vertex _ _ _ := F.fusion
  propagator S := diagonal fun a => (F.denominator offset scale (X S) a)⁻¹

def siteBranch (R : Finset (Fin m) → Matrix A A ℂ) (ext : ℕ → A → ℂ) : Tree m → ℕ → A → ℂ
  | .tip, i => ext i
  | .node j L B, i => R (WordPlanarTrees.Tree.node j L B).gaps *ᵥ
      (siteBranch R ext L i * siteBranch R ext B (i+L.tips))

def siteDiagram (R : Finset (Fin m) → Matrix A A ℂ) (ext : ℕ → A → ℂ) : Tree m → ℕ → A → ℂ
  | .tip, i => ext i
  | .node _ L B, i => siteBranch R ext L i * siteBranch R ext B (i+L.tips)

omit [DecidableEq A] in
private theorem branch_congr (R Q : Finset (Fin m) → Matrix A A ℂ) (ext : ℕ → A → ℂ)
    (T : Tree m) (i : ℕ) (h : ∀ S ∈ T.branchChannels, R S = Q S) :
    siteBranch R ext T i = siteBranch Q ext T i := by
  induction T generalizing i with
  | tip => rfl
  | node j L B hl hr =>
    simp only [siteBranch]
    rw [h _ (.head _),hl i (fun S hs => h S (.tail _ (List.mem_append_left _ hs))),
      hr _ (fun S hs => h S (.tail _ (List.mem_append_right _ hs)))]

omit [DecidableEq A] in
private theorem diagram_congr (R Q : Finset (Fin m) → Matrix A A ℂ) (ext : ℕ → A → ℂ)
    (T : Tree m) (i : ℕ) (h : ∀ S ∈ T.channels, R S = Q S) :
    siteDiagram R ext T i = siteDiagram Q ext T i := by
  cases T with
  | tip => rfl
  | node j L B =>
    rw [siteDiagram,siteDiagram,branch_congr R Q ext L i (fun S hs => h S (List.mem_append_left _ hs)),
      branch_congr R Q ext B _ (fun S hs => h S (List.mem_append_right _ hs))]

theorem tree_in_site_basis (offset scale : ℝ) (X : Finset (Fin m) → ℝ) (ext : ℕ → A → ℂ)
    (T : Tree m) (i : ℕ) :
    let d := F.speciesData offset scale X ext
    let R := fun S => F.green offset scale (X S)
    SpeciesTree.diagramCurrent d T i = F.analyze *ᵥ siteDiagram R ext T i ∧
      SpeciesTree.branchCurrent d T i = F.analyze *ᵥ siteBranch R ext T i := by
  let d := F.speciesData offset scale X ext
  let R := fun S => F.green offset scale (X S)
  induction T generalizing i with
  | tip =>
    refine ⟨rfl,funext fun a => ?_⟩
    exact SpeciesTree.branchCurrent_tip d i a
  | node j L B hl hr =>
    let T := WordPlanarTrees.Tree.node j L B
    have hd : SpeciesTree.diagramCurrent d T i = F.analyze *ᵥ siteDiagram R ext T i := by
      funext a
      rw [SpeciesTree.diagramCurrent_node]
      change (∑ b, ∑ c, F.fusion a b c * SpeciesTree.branchCurrent d L i b *
        SpeciesTree.branchCurrent d B (i+L.tips) c) = _
      rw [fuse, (hl i).2, (hr _).2]
      simp only [mulVec_mulVec,F.synth_analyze,one_mulVec]
      rfl
    refine ⟨hd,funext fun a => ?_⟩
    rw [SpeciesTree.branchCurrent_node]
    change (diagonal (fun a => (F.denominator offset scale (X T.gaps) a)⁻¹) *ᵥ
      SpeciesTree.diagramCurrent d T i) a = _
    rw [hd]
    change _ = (F.analyze *ᵥ ((F.synth * _ * F.analyze) *ᵥ siteDiagram R ext T i)) a
    simp only [mulVec_mulVec,← mul_assoc,F.analyze_synth,one_mul]
    rfl

/-- Any off-pole finite reversible model with a spectral frame can be
computed directly from its site transition matrix. The kinematics need
only avoid poles on internal intervals. The equality is at every multiplicity. -/
theorem observe_eq_site_resolvent (offset scale : ℝ) (X : Finset (Fin m) → ℝ) (ext : ℕ → A → ℂ)
    (away : ∀ S, S.Nonempty → S ≠ Finset.univ → WordGeometry.Interval S →
      ∀ a, F.denominator offset scale (X S) a ≠ 0) (a : A) :
    SpeciesTree.observe (F.speciesData offset scale X ext) Finset.univ 0 a =
      ∑ T ∈ trees Finset.univ,
        (F.analyze *ᵥ siteDiagram (fun S => (kinetic P offset scale (X S))⁻¹) ext T 0) a := by
  rw [SpeciesTree.observe_eq_treeSum,SpeciesTree.treeSum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [(tree_in_site_basis F offset scale X ext T 0).1]
  apply congrArg (fun v => (F.analyze *ᵥ v) a)
  apply diagram_congr
  intro S hS
  obtain ⟨hn,hi,hs⟩ := ((mem_trees _ _).mp hT).channels_intervals (WordGeometry.interval_univ m) hS
  exact (inv_kinetic F offset scale _ (away S hn hs.ne hi)).symm

end
end MarkovScattering.ChargedSpectrum.Sites


