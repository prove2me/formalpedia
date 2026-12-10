-- Prove2me | solution 1 for Mata2024.Bridges.modelPairCumulativeCashRealSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:02:44.617859+00:00
-- url     : https://prove2.me/submissions/ffb8967b-7926-44d8-8509-384c9360b54d

import Theorems.hex_5b.hex_10.Thm_Mata2024_Bridges_modelPairCumulativeCashCounts
import Theorems.hex_21.hex_b4.Thm_Mata2024_Bridges_cumulativeCountRealSandwich
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a3.hex_aa.Thm_Noba2021_Bridges_modelAlternatingCountMoments
import Theorems.hex_82.hex_68.Thm_Noba2021_Bridges_modelCanonicalEpisodeSpecification
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (q x a b : ℝ) (hq : 0<q) (ha : 0<a) (hab : a<b)
    (A B C D : ℕ→Ω→WithTop ℝ≥0)
    (hA0 : A 0 = firstAbove (lower M x) a)
    (hC0 : C 0 = firstAbove (lower M x) b)
    (hCycle : ∀ (u : ℝ) (U V : ℕ→Ω→WithTop ℝ≥0), (u=a ∧ U=A ∧ V=B) ∨ (u=b ∧ U=C ∧ V=D) →
      let E (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) u ()
      ∀ n, (∀ ω, U n ω=⊤ → V n ω=⊤) ∧ (∀ ω, V n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := E (fun v => M.X (s+v) ω-M.X s ω)
          (V n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, V n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := E (fun v => -(M.X (s+v) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L))
    (hAF : ∀ᵐ ω ∂P, (∀ n, A n ω ≤ B n ω ∧ B n ω ≤ A (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < A n ω ∧ (t:WithTop ℝ≥0) < B n ω)
    (hCF : ∀ᵐ ω ∂P, (∀ n, C n ω ≤ D n ω ∧ D n ω ≤ C (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < C n ω ∧ (t:WithTop ℝ≥0) < D n ω)
    (L R U V : Ω×ℝ→ℝ)
    (hLR : ∀ᵐ ω ∂P, ∀ t,L (ω,t)=(barrier M a x).L t.toNNReal ω ∧
                           R (ω,t)=(barrier M a x).R t.toNNReal ω)
    (hUV : ∀ᵐ ω ∂P, ∀ t,U (ω,t)=(barrier M b x).L t.toNNReal ω ∧
                           V (ω,t)=(barrier M b x).R t.toNNReal ω) :
    let N (E : ℕ→Ω→WithTop ℝ≥0) (z : Ω×ℝ) :=
      ∑' n, @ite ℝ≥0∞ ((E n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
        (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (E n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
    let l (z : Ω×ℝ) := (L z-U z)/(b-a)
    let r (z : Ω×ℝ) := (R z-V z)/(b-a)
    ∀ᵐ z ∂P.prod (expMeasure q), (N C z).toReal≤l z ∧ l z≤(N A z).toReal ∧
      (N D z).toReal≤r z ∧ r z≤(N B z).toReal := by
  dsimp only
  let μ := P.prod (expMeasure q)
  let N (E : ℕ→Ω→WithTop ℝ≥0) (z : Ω×ℝ) :=
    ∑' n, @ite ℝ≥0∞ ((E n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
      (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (E n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
  let π := barrier M a x
  let ρ := barrier M b x
  let l (z : Ω×ℝ) := (L z-U z)/(b-a)
  let r (z : Ω×ℝ) := (R z-V z)/(b-a)
  have he : 0<b-a := sub_pos.mpr hab
  have hb : 0<b := ha.trans hab
  have hπ := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have hρ := (Noba2021.reflection_exists P F M b x (Or.inl hb)).1
  have hπ0 := Noba2021.Bridges.barrierTimeZeroClip M a x π hπ
  have hρ0 := Noba2021.Bridges.barrierTimeZeroClip M b x ρ hρ
  have hm := Noba2021.barrier_perturbation P F M a b x (Or.inl ha) hab
  have hG := Mata2024.Bridges.modelPairCumulativeCashCounts M q x a b hq ha hab
    A B C D hA0 hC0 hCycle hAF hCF
  have hTop (E : ℕ→Ω→WithTop ℝ≥0) (ω : Ω) (t : ℝ)
      (h : ∃ K,∀ n ≥ K,(t.toNNReal:WithTop ℝ≥0)<E n ω) : N E (ω,t) ≠ ⊤ := by
    obtain ⟨K,hK⟩ := h
    unfold N
    rw [tsum_eq_sum (s:=Finset.range K)]
    · exact ENNReal.sum_ne_top.mpr (fun n _ =>
        @ite_ne_top ℝ≥0∞ _ _ (LinearOrder.toDecidableLE (α:=ℝ≥0∞)
          (E n ω) (t.toNNReal:ℝ≥0∞)) 1 0
          (fun _ => ENNReal.one_ne_top) (fun _ => ENNReal.zero_ne_top))
    · intro n hn
      have hh := hK n (by simpa using hn)
      exact if_neg hh.not_ge
  have hGood (p : Ω → Prop) (h : ∀ᵐ ω ∂P,p ω) : ∀ᵐ z ∂μ,p z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  have hTopA : ∀ᵐ z ∂μ,N A z≠⊤ :=
    (hGood _ hAF).mono (fun z hz => by
      obtain ⟨K,hK⟩ := hz.2 z.2.toNNReal
      exact hTop A z.1 z.2 ⟨K,fun n hn => (hK n hn).1⟩)
  have hTopB : ∀ᵐ z ∂μ,N B z≠⊤ :=
    (hGood _ hAF).mono (fun z hz => by
      obtain ⟨K,hK⟩ := hz.2 z.2.toNNReal
      exact hTop B z.1 z.2 ⟨K,fun n hn => (hK n hn).2⟩)
  apply Mata2024.Bridges.cumulativeCountRealSandwich μ (N A) (N B) (N C) (N D) l r hTopA hTopB
  filter_upwards [hGood _ hG,hGood _ hm,hGood _ hπ0,hGood _ hρ0,hGood _ hLR,hGood _ hUV]
    with z hg hm hπz hρz h1 h2
  obtain ⟨ω,t⟩ := z
  have hL₀ : 0≤π.L 0 ω-ρ.L 0 ω := by
    rw [hπz.1,hρz.1]
    exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  have hR₀ : 0≤π.R 0 ω-ρ.R 0 ω := by rw [hπz.2,hρz.2,sub_self]
  have hl : 0≤l (ω,t) := by
    unfold l
    rw [(h1 t).1,(h2 t).1]
    exact div_nonneg (hL₀.trans (hm.1 bot_le)) he.le
  have hr : 0≤r (ω,t) := by
    unfold r
    rw [(h1 t).2,(h2 t).2]
    exact div_nonneg (hR₀.trans (hm.2.1 bot_le)) he.le
  refine ⟨hl,hr,?_⟩
  have h (E : ℕ→Ω→WithTop ℝ≥0) : N E (ω,t) =
        ∑' n, if E n ω≤(t.toNNReal:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0 := by
    unfold N
    congr 1
  rw [h C,h A,h D,h B]
  dsimp only [l,r]
  rw [(h1 t).1,(h2 t).1,(h1 t).2,(h2 t).2]
  exact ⟨(hg _).1.1,(hg _).1.2,(hg _).2.1,(hg _).2.2⟩
