-- Prove2me | solution 1 for GlobalTheory.TraceLattice.leafData_of_onTie_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:44:21.274287+00:00
-- url     : https://prove2.me/submissions/d517b483-0de6-4fdd-8192-c1f074630025

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Theorems.hex_3f.hex_bb.Thm_GlobalTheory_FormTies_shortTh_fg
import Theorems.hex_3b.hex_c3.Thm_GlobalTheory_OnTies_OnTie_Th0_le_ThK
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_TraceLattice_exists_isSeries
import Theorems.hex_d2.hex_6b.Thm_GlobalTheory_TraceLattice_mv_series
import Theorems.hex_39.hex_78.Thm_GlobalTheory_TraceLattice_spanK_fg_cusp
import Theorems.hex_6d.hex_71.Thm_GlobalTheory_TraceLattice_sum_eq_trace_cusp
import Theorems.hex_ec.hex_4c.Thm_GlobalTheory_TraceLattice_trace_mem_eig
import Theorems.hex_9f.hex_9e.Thm_GlobalTheory_TraceLattice_trace_mem_thetaEig
import Theorems.hex_83.hex_27.Thm_GlobalTheory_TraceLattice_trace_of_mem_eig
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.OnTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open GlobalTheory.FormTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
end GlobalTheory.OnTies
end
end
section
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
section Rec
variable {K : Type} [Field K] [NumberField K] (eO : 𝓞 K ≃+* D.what₂.O)
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra (𝓞 K) (R j)]
  [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)]
end Rec
end Formalism.L2.Pj
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Forms
variable {T : Full D} {h : LawsP T.toTop} {j : ℕ} {w : WeightFamilies.Wt D j} {K : Type} [Field K] [NumberField K]
  [Algebra (recB h.toLawsCore).KO K] {n : ℕ}
  {z : (Fin n → K) ≃ₗ[K] K ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp j w} {P : Type} [Group P]
  {ρ : Representation K P (Fin n → K)} {U : Subgroup P} [Fintype U] {ψ : P → 𝓞 K}
  {ℓ : P → (LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l)}
  {act : P → (recB h.toLawsCore).Cusp j w → (recB h.toLawsCore).Cusp j w}
theorem thetaEig_le_eig (hT : LawsFull T) (hj : InR D j) (hxi : TwistTrivialOnRational T j) (hn : w.n = D.R.nV)
    (hρ : ∀ g F, ρ g (z.symm (1 ⊗ₜ F)) = z.symm (1 ⊗ₜ act g F)) (hact : IsLevAct T.toTop h j w ℓ act)
    (hdet : ∀ u ∈ U, DetOne (ℓ u)) (hψ : ∀ a ∈ U, ∀ b ∈ U, ψ (a * b) = ψ a * ψ b) :
    thetaEig h j w z U ψ ℓ ≤ (eig ρ U ψ).restrictScalars (𝓞 K) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, ⟨Λ, N, x₀, Q, x, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
  have hG : GoodDatum T.toTop j w Λ N Q := ⟨h1, h2, h3, h4, h6⟩
  obtain ⟨f₀, s₀⟩ := exists_isSeries hT.sh hj hG (x := x₀) (by simpa [hn] using h5)
  have key : ∀ u : U, ((act u (f u)).1 : T.R j) = f₀ := fun u => (hact _ _).trans
    (mv_series T hT hj hxi (hn ▸ Nat.le_add_right _ _) (hdet _ u.2) hG (h7 u).1
      ⟨by simpa [hn] using (h7 u).2.1, (cutR_le T.C _ _ (f u).2).1, (h7 u).2.2⟩ s₀)
  have e := sum_eq_trace_cusp ψ hρ (f := f) (y := act (1 : U) (f 1)) fun u => Subtype.ext ((key u).trans (key 1).symm)
  exact (congrArg (· ∈ eig ρ U ψ) e).mpr (trace_mem_eig hψ _)
end Forms
end GlobalTheory.TraceLattice
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Main
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
theorem clauses_of_onTie {T : Full D} [Algebra T.J.Q.c.F D.what₂.LL] {R : RealDat D A T.J.Q.c.F}
    {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
    {h : LawsP T.toTop} {fw : FWTie T.J R κ v₀} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ}
    {ι : Fin D.R.m} {wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)} {nT : ℕ}
    {O : OnObj S P oc} {v : HeightOneSpectrum (𝓞 D.what₂.LL)} {i : Bs.J}
    {z : (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
      D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
    {act : P → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
    {inc : P →* G}
    {ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l)}
    {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
    {y : (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A ι (R.mu v) U ψ) → D.what₂.LL)}
    (t : OnTie h fw hinj EX p ι wL wF nT O v i z act inc ℓ U ψ ph y) (hT : LawsFull T)
    (hxi : TwistTrivialOnRational T ((ι : ℕ) + 1)) (hn : (κ ι).n = D.R.nV) (hl : (κ ι).LastPos) (hdet : DetOneOn U ℓ)
    (hfg : (O.ThK v i).FG) :
    (O.Th0 v i).FG ∧ O.Th0 v i ≤ (eig (O.ρ i) O.U O.ψ).restrictScalars (𝓞 D.what₂.LL) ∧
      sc ((Nat.card O.U : ℕ) : D.what₂.LL) (cut (eig (O.ρ i) O.U O.ψ) (O.ThK v i)) ≤ O.Th0 v i := by
  haveI := Fintype.ofFinite O.U
  have hU : ∀ u ∈ O.U, inc u ∈ U := fun u hu => by rwa [t.U_eq] at hu
  have h1 : O.ψ 1 = 1 := RingOfIntegers.ext ((t.ψ_eq 1 (hU 1 (one_mem _))).trans (by
    rw [show (⟨inc 1, hU 1 (one_mem _)⟩ : U) = 1 from Subtype.ext (map_one inc), map_one]; rfl))
  have hψ : ∀ a ∈ O.U, ∀ b ∈ O.U, O.ψ (a * b) = O.ψ a * O.ψ b := fun a ha b hb =>
    RingOfIntegers.ext ((t.ψ_eq _ (hU _ (mul_mem ha hb))).trans (by
      rw [show (⟨inc (a * b), hU _ (mul_mem ha hb)⟩ : U) = ⟨inc a, hU a ha⟩ * ⟨inc b, hU b hb⟩ from
        Subtype.ext (map_mul inc a b), map_mul, Units.val_mul, ← t.ψ_eq a, ← t.ψ_eq b]
      exact (map_mul (algebraMap (𝓞 D.what₂.LL) D.what₂.LL) _ _).symm))
  have hd : ∀ u ∈ O.U, DetOne (ℓ (inc u)) := fun u hu => hdet _ (hU u hu)
  refine ⟨hfg.of_le (t.Th0_le_ThK hn), ?_, ?_⟩
  · rw [t.Th0_eq]
    exact thetaEig_le_eig hT (inR_succ ι) hxi hn t.rho_eq t.act_eq hd hψ
  · rintro _ ⟨x, ⟨hx, he⟩, rfl⟩
    rw [t.ThK_eq] at hx
    rw [t.Th0_eq]
    have := trace_mem_thetaEig (ψ := O.ψ) hT (inR_succ ι) hxi hn hl t.rho_eq t.act_eq hd hx
    rwa [trace_of_mem_eig h1 hψ he] at this
end Main
end GlobalTheory.TraceLattice
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Main
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {O : OnObj S P oc} {inc : P →* G} {U : Subgroup G}
  {ψ : U →* D.what₂.LLˣ}
theorem leafData_of_onTie
    (H : AtPair S fun v => ∀ i, TiedAt A hinj EX O inc U ψ (fun _ _ _ X _ ka _ _ _ => ShortSpanFG X ka) v i) :
    LeafData O := by
  have key : ∀ v i, TiedAt A hinj EX O inc U ψ (fun _ _ _ X _ ka _ _ _ => ShortSpanFG X ka) v i →
      (O.Th0 v i).FG ∧ O.Th0 v i ≤ (eig (O.ρ i) O.U O.ψ).restrictScalars (𝓞 D.what₂.LL) ∧
        sc ((Nat.card O.U : ℕ) : D.what₂.LL) (cut (eig (O.ρ i) O.U O.ψ) (O.ThK v i)) ≤ O.Th0 v i := by
    rintro v i ⟨T, _, R, κ, v₀, h, fw, p, ι, wL, wF, nT, z, act, ℓ, ph, y, t, hT, hxi, hn, hl, hdet, hfg⟩
    exact clauses_of_onTie t hT hxi hn hl hdet (t.ThK_eq ▸ spanK_fg_cusp z hfg)
  exact fun w hw => ⟨fun i => key w i ((H w hw).1 i), fun i => key _ i ((H w hw).2 i)⟩
end Main
end GlobalTheory.TraceLattice
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {O : OnObj S P oc} {inc : P →* G} {U : Subgroup G}
  {ψ : U →* D.what₂.LLˣ}
theorem solution
    (H : AtPair S fun v => ∀ i, TiedAt A hinj EX O inc U ψ (fun B _ j X p ka wL wF nT => 0 < p ∧
      Formalism.MainNotions.Gaps.EtaleWeightGaps.LatAt B j ka ∧ WeightAlgebra.H2 X (scalOfP B hinj EX p ka wL wF nT) ka wL wF) v i) : LeafData O := by
  have key : ∀ v i, TiedAt A hinj EX O inc U ψ (fun B _ j X p ka wL wF nT => 0 < p ∧
      Formalism.MainNotions.Gaps.EtaleWeightGaps.LatAt B j ka ∧ WeightAlgebra.H2 X (scalOfP B hinj EX p ka wL wF nT) ka wL wF) v i →
      TiedAt A hinj EX O inc U ψ (fun _ _ _ X _ ka _ _ _ => ShortSpanFG X ka) v i := by
    rintro v i ⟨T, _, R, κ, v₀, h, fw, p, ι, wL, wF, nT, z, act, ℓ, ph, y, t, hT, hxi, hn, hl, hdet, hp, hL, hH⟩
    exact ⟨T, _, R, κ, v₀, h, fw, p, ι, wL, wF, nT, z, act, ℓ, ph, y, t, hT, hxi, hn, hl, hdet,
      shortTh_fg _ hinj EX hp _ _ _ _ hL hH⟩
  exact leafData_of_onTie fun w hw => ⟨fun i => key w i ((H w hw).1 i), fun i => key _ i ((H w hw).2 i)⟩
