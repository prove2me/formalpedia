-- Prove2me | solution 1 for GlobalTheory.BaseABC.condA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:53:39.179349+00:00
-- url     : https://prove2.me/submissions/a7d5e768-8bbc-4c95-9b01-ad8dc9ad3761

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_60.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaReductionBaseLatticeBounds
import Theorems.hex_9f.hex_af.Thm_GlobalTheory_BaseABC_trD_mem
import Theorems.hex_6e.hex_ee.Thm_GlobalTheory_BaseABC_tr_of
import Theorems.hex_47.hex_74.Thm_GlobalTheory_BaseABC_mem_of_card_smul
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_BaseABC_exists_lift
import Theorems.hex_a4.hex_9a.Thm_GlobalTheory_BaseABC_j_tr
import Theorems.hex_38.hex_7f.Thm_GlobalTheory_BaseABC_X_pow_smul
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_PadicUnitGen_exists_lift
import Theorems.hex_d5.hex_8a.Thm_GlobalTheory_PhiGam_mem_sh_iff_smul_mem
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_TorsionCard_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseABC
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀)
variable {k : Type} [Field k] [Algebra O k] {l : ℕ} [Fact l.Prime] [CharP k l] {n : ℕ} {R : RingPG k l}
  {ι : k⸨X⸩ →ₐ[k] k⸨X⸩}
variable {W}
variable {F : DFun R n G} {τ : ZMod n → ZMod n₀} {γ : W.Gam} (p : Pres W F ι τ γ)
  {T : LocLat G Qp LL O} {A : Ob k G} {q : ↥T.L.T →ₗ[O] (Fin A.m → k)}
namespace GlobalTheory.BaseABC
theorem _root_.solution (hι : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι) (ha : DelAct W k l) (hp : PD.p = l) (hs : W.s = 1)
    (hk : Function.Surjective (algebraMap O k)) (hq : Onto T A q) (N : Lats k n A.m)
    (hN : ∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y) (i : ZMod n) (w : ℕ)
    (h : ∀ x ∈ W.N T, W.Q ^ w • (letE (τ i) : LetA O n₀) • W.φD T x ∈ W.N T) :
    pull ((F.D A).φ i) (N (i - 1)) ≤ sh (-(w : ℤ)) (N i) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (hN _ _).1 hy
  obtain ⟨u, hu⟩ := exists_lift (W := W) hι hp hs hk
  rw [SetLike.mem_coe, mem_sh_iff_smul_mem, neg_neg, ← X_pow_smul, ← p.j_φ T A q hq i x (φΔ x) rfl]
  apply mem_of_card_smul ha
  rw [← j_tr p hq i _ _ _ (tr_of hι ha _ _ (hu (τ i) w))]
  refine (hN _ _).2 ⟨_, trD_mem W T ?_, rfl⟩
  rw [mul_smul, mul_smul]
  exact (W.N T).smul_mem _ (h x hx)
end GlobalTheory.BaseABC
