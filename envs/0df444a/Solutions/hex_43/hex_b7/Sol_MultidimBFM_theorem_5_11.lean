-- Prove2me | solution 1 for MultidimBFM.theorem_5_11
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:57:12.837354+00:00
-- url     : https://prove2.me/submissions/59b64fbf-4981-4f60-b985-87b24cdb5d94

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
open MultidimBFM Finset SantaClausNSW.MaxMin

theorem solution : ¬ (
    (∀ γ : ℝ, 1 ≤ γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsXOSGenSel owner C v B (1 / 2) sel →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)), IsM1Sel owner C v B m1sel →
      ∀ (m2sel : Fin k → ℝ → CostFn n → Fin n), IsM2Sel owner C v m2sel →
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          α * optBench owner v B c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
              pay).expValue v c) ∧
    (∀ γ : ℝ, 2 < γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∃ P : Program, ∃ p' : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C v (B : ℝ) γ knap ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsXOSGenApxSel owner C v (B : ℝ) (1 / 2) knap sel ∧
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C v (B : ℝ) γ apx ∧
      ∃ m1sel : Fin k → ℝ → CostFn n → Finset (Fin n), IsM1Sel owner C v (B : ℝ) m1sel ∧
      ∃ m2sel : Fin k → ℝ → CostFn n → Fin n, IsM2Sel owner C v m2sel ∧
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p)
            (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).IsUniversallyBF
            owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          α * optBench owner v (B : ℝ) c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p'.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay) c)) := by
  classical
  intro h
  obtain ⟨_, _, _, _, _, _, _, H⟩ := h.2 3 (by norm_num)
  let own : Fin 0 → Fin 1 := fun _ => 0
  let C : Fin 1 → Set (CostFn 0) := fun _ => ∅
  let v : Finset (Fin 0) → ℝ := fun _ => 0
  have hv : IsValuation v := ⟨rfl, fun _ => le_rfl⟩
  have hx : CompDesignBFM.IsXOS v := by
    refine ⟨{fun _ => 0}, ?_⟩
    intro S
    simp [v, IsGreatest]
  let orc : Profile 0 1 → Oracle := fun _ _ => []
  have ho : IsCDemandOracleFamily own C v orc := by
    refine ⟨⟨by intros; rfl, by intros; rfl⟩, ?_⟩
    intro c hc
    exact False.elim (hc 0)
  obtain ⟨_, _, _, _, _, _, _, _, f, _⟩ := H (by decide : 0 < 1) own C
    (by intro i ci hi; exact False.elim hi) (by intro i ci hi; exact False.elim hi)
    v hv hx 1 (by decide) orc ho
  exact Fin.elim0 (f 0 0 (fun _ => 0))
