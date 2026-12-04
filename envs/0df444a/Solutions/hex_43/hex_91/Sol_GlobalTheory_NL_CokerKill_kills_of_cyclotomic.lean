-- Prove2me | solution 1 for GlobalTheory.NL.CokerKill.kills_of_cyclotomic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:40:20.454405+00:00
-- url     : https://prove2.me/submissions/976749c0-9982-436b-af86-2a1e53fe9c04

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Definitions.hex_34.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XXPowMemOfQQPowMulMemMapPhi
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelCrystallineSurjectionKilledByXPow
import Theorems.hex_21.hex_57.Thm_GlobalTheory_NL_CokerKill_single_eq_mul
import Theorems.hex_2b.hex_55.Thm_GlobalTheory_NL_CokerKill_key_inclusion
import Theorems.hex_5d.hex_6d.Thm_GlobalTheory_NL_CokerKill_kills_of_mem_ann
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_f2.Thm_GlobalTheory_Cyc_XX_pow_mem_of_QQ_pow_mul_mem_map_phi
import Theorems.hex_15.hex_4e.Thm_GlobalTheory_Cyc_phi_free
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_7f.hex_fc.Thm_GlobalTheory_Fon_EE_inj
import Theorems.hex_83.hex_44.Thm_GlobalTheory_Per_ExactMult_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CokerKill
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (π : LatHom T₁.L T₂.L)
namespace GlobalTheory.NL.CokerKill
theorem _root_.solution {l : ℕ} [Fact l.Prime] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra ℤ_[l] O] [NeZero n]
    (hl0 : (l : O) ≠ 0) (hu : ¬ IsUnit (l : O)) (hp : PD.p = l) {s : ℕ} (hWs : W.s = s)
    (hφ : W.φ₀ = GlobalTheory.Cyc.phi l O) (hX : ∀ i, W.X i = GlobalTheory.Cyc.XX l O s)
    (hQ : ∀ i, W.Q i = GlobalTheory.Cyc.QQ l O s)
    (hQu : IsUnit (algebraMap (LetA O n) W.EE ((W.φA ^ 0) W.Q)))
    (hcard : l ≠ 2 → s = 1 → Module.finrank K₀ K ∣ l - 1)
    (c1 : IsCrys PD T₁.ρ) (c2 : IsCrys PD T₂.ρ) {r : ℕ}
    (hb : Nonempty (Module.Basis (Fin r) (LetA O n) (W.N T₂))) (M h : ZMod n → ℕ)
    (h1 : JumpsLet W T₁ M h → p5 W T₁ M h) (h2 : JumpsLet W T₁ M h → p5 W T₂ M h)
    (hc : ∃ c : ℕ, ∀ z ∈ W.N T₂, (∃ y ∈ W.N T₁, W.map π y = ((l : ℕ) : LetA O n) ^ c • z) ∧
      ∃ y ∈ W.N T₁, W.map π y = (letπ : LetA O n) ^ c • z) : wachLengthLatticeMap W π M h := by
  intro _ hJ
  replace h1 := h1 hJ
  replace h2 := h2 hJ
  obtain ⟨b⟩ := hb
  obtain ⟨c, hc⟩ := hc
  have hs1 : 1 ≤ s := hWs ▸ W.s_pos
  have hQr : ∀ a, a * W.Q = 0 → a = 0 := fun a ha => by
    apply W.EE_inj
    rw [pow_zero, AlgHom.one_apply] at hQu
    rw [map_zero, ← hQu.mul_left_eq_zero, ← map_mul, ha, map_zero]
  have hmain : ∀ i, W.X i ^ (⨆ j, (M j + h j)) ∈ ann W π i := by
    intro i
    rw [hX]
    refine GlobalTheory.Cyc.XX_pow_mem_of_QQ_pow_mul_mem_map_phi l _ hl0 hu s _ _ c hs1 (ann W π)
      (fun i y hy => ?_) (fun i g hg => ?_) i
    · obtain ⟨x, hx, e⟩ := (hc y hy).2
      have e2 : (Pi.single i (PowerSeries.X ^ c) : LetA O n) = Pi.single i 1 * letπ ^ c := by
        rw [mul_comm, ← single_eq_mul, mul_one]; rfl
      rw [e2, mul_smul]
      exact Submodule.smul_mem _ _ ⟨x, hx, e⟩
    · rw [← hQ i, ← hφ]
      refine key_inclusion W π (fun j : Fin l => (1 + PowerSeries.X) ^ (j : ℕ)) ?_ c1 c2 b hQr M h
        h1 h2 _ i (le_ciSup (f := fun j => M j + h j) (Set.finite_range _).bddAbove i) g hg
      rw [hφ]
      exact GlobalTheory.Cyc.phi_free l _ hl0 hu
  refine ⟨fun i y hy => kills_of_mem_ann W π i _ (hmain i) y hy, ?_⟩
  rintro hs π' - ⟨w, rfl⟩ i y hy -
  refine kills_of_mem_ann W π i _ ?_ y hy
  have hl : l ≠ 2 := fun e => by
    have := W.s_two (hp.trans e)
    omega
  obtain ⟨s', hs'⟩ := hcard hl (hWs.symm.trans hs)
  have hXi : W.X i = PowerSeries.X := by
    rw [LocWach.X, hs]; rfl
  have h2l := (Fact.out : l.Prime).two_le
  have hm := hmain i
  rw [hXi] at hm
  rw [hp]
  generalize (⨆ j, (M j + h j)) = H at *
  generalize Module.finrank K₀ K = e at *
  have he : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hs'; omega
  have hle : H ≤ (l - 1) / e * ⌈((e * H : ℕ) : ℚ) / ((l : ℚ) - 1)⌉₊ := by
    have h3 := Nat.le_ceil (((e * H : ℕ) : ℚ) / ((l : ℚ) - 1))
    generalize ⌈((e * H : ℕ) : ℚ) / ((l : ℚ) - 1)⌉₊ = a at *
    have h4 : (l : ℚ) - 1 = ((e * s' : ℕ) : ℚ) := by
      rw [← hs', Nat.cast_sub (by omega), Nat.cast_one]
    have h5 : 0 < e * s' := by omega
    rw [h4, div_le_iff₀ (by exact_mod_cast h5)] at h3
    have h6 : e * H ≤ a * (e * s') := by exact_mod_cast h3
    rw [hs', Nat.mul_div_cancel_left _ he]
    exact Nat.le_of_mul_le_mul_left (h6.trans_eq (by ring)) he
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [mul_pow, ← pow_mul, hd, pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hm)
end GlobalTheory.NL.CokerKill
