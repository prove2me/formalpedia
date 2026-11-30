-- Prove2me | Definitions.hex_05.hex_2b.Def_OAI_Combinatorics_HoneycombCorridor_RationalPotential
-- name    : OAI_Combinatorics_HoneycombCorridor_RationalPotential
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T10:31:41.764542+00:00
-- url     : https://prove2.me/theorems/052b4cfe-882f-4675-ae18-227f4bd79c3b
-- title:
--   Finite rational flows on the honeycomb and their prefix potentials
-- statement:
--   This is the rational-coefficient version of the integer face-potential construction. Faces are indexed by $\mathbb Z^2$.
--
--   1. **Row prefix sums.** For finitely supported $f:\mathbb Z^2\to\mathbb Q$, $\mathrm{facePrefix}(f)(i,j)=\sum_{a_1\le i}f(a_1,j)$; consecutive differences recover $f$, and the prefix vanishes left of the face radius and outside the occupied rows.
--   2. **Finite rational flows.** A finite honeycomb flow over $\mathbb Q$ is a triple of finitely supported functions $q_0,q_1,q_2$ conserved at up and down vertices:
--   $$
--   q_0(i,j)+q_1(i,j)+q_2(i,j)=0,\qquad q_0(i,j+1)+q_1(i,j)+q_2(i+1,j)=0 .
--   $$
--   3. **Potential.** The flow potential is the row prefix of $q_0$. Its vertical differences are $-q_2(i+1,j)$, it vanishes to the right of the support of $q_2$, and hence defines a finitely supported rational face function.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/HoneycombCorridor/RationalPotential.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/HoneycombCorridor/RationalPotential.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the HoneycombBridgeFiniteness mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_67.hex_8d.Def_HoneycombBridgeFiniteness
import Definitions.hex_1a.hex_ef.Def_OAI_Combinatorics_HoneycombCorridor_Basic
import Definitions.hex_a3.hex_71.Def_OAI_Combinatorics_HoneycombCorridor_Excursions
import Definitions.hex_e4.hex_3b.Def_OAI_Combinatorics_HoneycombCorridor_IntegerPotential
import Definitions.hex_4c.hex_b6.Def_OAI_Combinatorics_HoneycombCorridor_EdgeFlow
import Definitions.hex_db.hex_58.Def_OAI_Combinatorics_HoneycombCorridor_Contours
import Definitions.hex_21.hex_9b.Def_OAI_Combinatorics_HoneycombCorridor_Cells

namespace OAI

noncomputable section

namespace PolynomialVacuumBridge.Corridor.QFlow

abbrev FaceIndex := ℤ × ℤ

noncomputable def facePrefix (f : FaceIndex →₀ ℚ) (i j : ℤ) : ℚ :=
  ∑ a ∈ f.support, if a.2 = j ∧ a.1 ≤ i then f a else 0

theorem facePrefix_difference (f : FaceIndex →₀ ℚ) (i j : ℤ) :
    facePrefix f i j - facePrefix f (i - 1) j = f (i,j) := by
  classical
  unfold facePrefix
  rw [← Finset.sum_sub_distrib]
  have ht (a : FaceIndex) :
      (if a.2 = j ∧ a.1 ≤ i then f a else 0) -
        (if a.2 = j ∧ a.1 ≤ i - 1 then f a else 0) =
        if a = (i,j) then f a else 0 := by
    rcases a with ⟨x,y⟩
    by_cases hy : y = j
    · subst y
      by_cases hx : x = i
      · subst x
        simp
      · have hh : x ≤ i ↔ x ≤ i - 1 := by omega
        simp [hx,hh]
    · simp [hy]
  simp_rw [ht]
  by_cases hm : (i,j) ∈ f.support
  · simp [hm]
  · have hz : f (i,j) = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hm
    simp [hm, hz]

def InFaceBox (M : ℕ) (a : FaceIndex) : Prop :=
  -(M : ℤ) ≤ a.1 ∧ a.1 ≤ M ∧ -(M : ℤ) ≤ a.2 ∧ a.2 ≤ M

noncomputable def faceRadius (f : FaceIndex →₀ ℚ) : ℕ :=
  f.support.sup fun a => a.1.natAbs + a.2.natAbs

theorem mem_support_in_box (f : FaceIndex →₀ ℚ) (a : FaceIndex)
    (ha : a ∈ f.support) : InFaceBox (faceRadius f) a := by
  have h : a.1.natAbs + a.2.natAbs ≤ faceRadius f := Finset.le_sup (f := fun a : FaceIndex => a.1.natAbs + a.2.natAbs) ha
  have hx : a.1.natAbs ≤ faceRadius f := le_trans (Nat.le_add_right _ _) h
  have hy : a.2.natAbs ≤ faceRadius f := le_trans (Nat.le_add_left _ _) h
  have hxi : |a.1| ≤ (faceRadius f : ℤ) := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hx)
  have hyi : |a.2| ≤ (faceRadius f : ℤ) := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hy)
  exact ⟨(abs_le.mp hxi).1,(abs_le.mp hxi).2,(abs_le.mp hyi).1,(abs_le.mp hyi).2⟩

theorem facePrefix_left_zero (f : FaceIndex →₀ ℚ) (i j : ℤ)
    (hi : i < -(faceRadius f : ℤ)) : facePrefix f i j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a ha
  have hb := (mem_support_in_box f a ha).1
  have hx : ¬a.1 ≤ i := by omega
  simp [hx]

theorem facePrefix_row_zero (f : FaceIndex →₀ ℚ) (i j : ℤ)
    (hj : j < -(faceRadius f : ℤ) ∨ (faceRadius f : ℤ) < j) :
    facePrefix f i j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a ha
  have hb := mem_support_in_box f a ha
  have hy : a.2 ≠ j := by intro h; rcases hb with ⟨h1,h2,h3,h4⟩; omega
  simp [hy]

theorem int_function_constant {f : ℤ → ℚ} (hf : ∀ i, f (i + 1) = f i)
    (i j : ℤ) : f i = f j := by
  have hzero (n : ℤ) : f n = f 0 := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n hn => exact (hf n).trans hn
    | pred n hn =>
      calc f (-(n : ℤ) - 1) = f (-n) := by simpa using (hf (-(n : ℤ) - 1)).symm
           _ = f 0 := hn
  exact (hzero i).trans (hzero j).symm

structure FiniteHoneycombFlow where
  q0 : FaceIndex →₀ ℚ
  q1 : FaceIndex →₀ ℚ
  q2 : FaceIndex →₀ ℚ
  up_conservation : ∀ i j, q0 (i,j) + q1 (i,j) + q2 (i,j) = 0
  down_conservation : ∀ i j, q0 (i,j+1) + q1 (i,j) + q2 (i+1,j) = 0

noncomputable def flowPotential (q : FiniteHoneycombFlow) (i j : ℤ) : ℚ :=
  facePrefix q.q0 i j

theorem flow_difference (q : FiniteHoneycombFlow) (i j : ℤ) :
    q.q0 (i,j+1) - q.q0 (i,j) = q.q2 (i,j) - q.q2 (i+1,j) := by
  have hu := q.up_conservation i j
  have hd := q.down_conservation i j
  linarith

theorem flowPotential_vertical (q : FiniteHoneycombFlow) (i j : ℤ) :
    flowPotential q i (j+1) - flowPotential q i j = -q.q2 (i+1,j) := by
  let H : ℤ → ℚ := fun k =>
    flowPotential q k (j+1) - flowPotential q k j + q.q2 (k+1,j)
  have hH : ∀ k, H (k+1) = H k := by
    intro k
    have h1 := facePrefix_difference q.q0 (k+1) (j+1)
    have h2 := facePrefix_difference q.q0 (k+1) j
    have hd := flow_difference q (k+1) j
    simp only [add_sub_cancel_right] at h1 h2
    dsimp [H,flowPotential]
    linarith
  let k : ℤ := -(faceRadius q.q0 : ℤ) - (faceRadius q.q2 : ℤ) - 2
  have hk0 : k < -(faceRadius q.q0 : ℤ) := by dsimp [k]; omega
  have hk2 : q.q2 (k+1,j) = 0 := by
    by_contra hne
    have hm := Finsupp.mem_support_iff.mpr hne
    have hb := (mem_support_in_box q.q2 (k+1,j) hm).1
    dsimp [k] at hb
    omega
  have hHz : H k = 0 := by
    dsimp [H,flowPotential]
    rw [facePrefix_left_zero _ _ _ hk0,facePrefix_left_zero _ _ _ hk0,hk2]
    norm_num
  have h := (int_function_constant hH i k).trans hHz
  dsimp [H] at h
  linarith

theorem flowPotential_right_zero (q : FiniteHoneycombFlow) (i j : ℤ)
    (hi : (faceRadius q.q2 : ℤ) ≤ i) : flowPotential q i j = 0 := by
  have hconstant : ∀ k, flowPotential q i (k+1) = flowPotential q i k := by
    intro k
    have hq : q.q2 (i+1,k) = 0 := by
      by_contra hne
      have hb := (mem_support_in_box q.q2 (i+1,k)
        (Finsupp.mem_support_iff.mpr hne)).2.1
      omega
    have h := flowPotential_vertical q i k
    rw [hq] at h
    linarith
  let k : ℤ := (faceRadius q.q0 : ℤ) + 1
  have hz : flowPotential q i k = 0 :=
    facePrefix_row_zero q.q0 i k (Or.inr (by dsimp [k]; omega))
  exact (int_function_constant hconstant j k).trans hz

theorem flowPotential_finite_support (q : FiniteHoneycombFlow) :
    Set.Finite {a : FaceIndex | flowPotential q a.1 a.2 ≠ 0} := by
  let M : ℤ := (faceRadius q.q0 : ℤ) + faceRadius q.q2 + 1
  apply (Set.finite_Icc (-M, -M) (M, M)).subset
  intro a ha
  change flowPotential q a.1 a.2 ≠ 0 at ha
  have hleft : -(faceRadius q.q0 : ℤ) ≤ a.1 := by
    by_contra h
    exact ha (facePrefix_left_zero q.q0 a.1 a.2 (by omega))
  have hright : a.1 < (faceRadius q.q2 : ℤ) := by
    by_contra h
    exact ha (flowPotential_right_zero q a.1 a.2 (by omega))
  have hbottom : -(faceRadius q.q0 : ℤ) ≤ a.2 := by
    by_contra h
    exact ha (facePrefix_row_zero q.q0 a.1 a.2 (Or.inl (by omega)))
  have htop : a.2 ≤ (faceRadius q.q0 : ℤ) := by
    by_contra h
    exact ha (facePrefix_row_zero q.q0 a.1 a.2 (Or.inr (by omega)))
  change (-M ≤ a.1 ∧ -M ≤ a.2) ∧ a.1 ≤ M ∧ a.2 ≤ M
  dsimp [M]
  omega

noncomputable def finiteFlowPotential (q : FiniteHoneycombFlow) : FaceIndex →₀ ℚ :=
  Finsupp.ofSupportFinite (fun a => flowPotential q a.1 a.2)
    (flowPotential_finite_support q)

end PolynomialVacuumBridge.Corridor.QFlow

end

end OAI


