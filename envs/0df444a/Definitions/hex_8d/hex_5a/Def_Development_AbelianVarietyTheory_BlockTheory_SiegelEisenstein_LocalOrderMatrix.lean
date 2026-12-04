-- Prove2me | Definitions.hex_8d.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_LocalOrderMatrix
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_LocalOrderMatrix
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:01:34.840228+00:00
-- url     : https://prove2.me/theorems/8d5a59e4-dd55-5b5c-a145-b954ddf8381d
-- title:
--   Local Order Matrix
-- statement:
--   Definitions and structural lemmas for Local Order Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/LocalOrderMatrix.lean

import Mathlib
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.LocalOrderMatrix
open GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SymChain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
def ordX (R : Ranks) (j : ℕ) : XIx (Fin R.k) (Fin R.t) j ≃ Fin (R.N j) :=
  ((finSumFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by unfold Ranks.N; ring))
def ordZ (R : Ranks) (s : ℕ) (hm : R.m = s + 2) :
    Ix (Fin R.k ⊕ Fin (s + 1)) (Fin R.t) (s + 2) ≃ Fin (R.N R.m - 1 + 0) :=
  ((finSumFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by
      have : R.N R.m = R.k + (s + 1) + (s + 2) * R.t + 1 := by unfold Ranks.N; rw [hm]; ring
      omega))
section Points
variable {E k : Type} [Field E] [Field k] (ι : E →+* k) {a b : ℕ} {I J : Type}
def locMat (e : I ≃ Fin b) (e' : J ≃ Fin a) (x : (Fin a → E) →ₗ[E] (Fin b → E)) : Matrix I J k :=
  Matrix.of fun r s => ι (x (Pi.single (e' s) 1) (e r))
def locVec (e : I ≃ Fin b) (y : Fin b → E) : I → k := fun r => ι (y (e r))
def locRow (e' : J ≃ Fin a) (η : (Fin a → E) →ₗ[E] E) : J → k := fun s => ι (η (Pi.single (e' s) 1))
end Points
def IsCompletionAt {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k]
    (P : HeightOneSpectrum (𝓞 E)) (ι : E →+* k) : Prop :=
  DenseRange ι ∧ ∀ a : E, P.valuation E a ≤ 1 ↔ ι a ∈ 𝒪[k]
section Match
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S₀ : Set ℕ}
  (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (P : rowSG Pr sel mu) (σ₀ : X.K →+* ℂ)
  {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k)
  {s : ℕ} (S : SymData k s R.k)
def Tied : Prop :=
  (S.ϖ : k) = ι (qOf P.1 : X.E) ∧
  (∀ a : X.E, IntAt P.1 ((qOf P.1 : X.E) * a) → (S.ψ (ι a) : ℂ) = σ₀ (cst.psi P a)) ∧
  (∀ a : X.E, IntAt P.1 a → cst.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a)) ∧
  ∀ i, i < R.m → ∀ (a : X.Eˣ) (c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ), IntAt P.1 (a : X.E) →
    (c : 𝓞 X.E ⧸ P.1.asIdeal) = redP P.1 (a : X.E) →
      ((S.μ (i + 1) (Units.map ι.toMonoidHom a) : ℂˣ) : ℂ) = σ₀ ((chiP Ch P.1 i c : X.Kˣ) : X.K)
def Deep (s : ℕ) : Prop :=
  ∀ A' B', cst.A ≤ A' → cst.B ≤ B' → ∀ i, i < s →
    E1at Ch sel mu { cst with A := A', B := B' } i P 1 1 = E1at Ch sel mu cst i P 1 1
variable [MeasurableSpace k] [BorelSpace k] (ν : Measure k)
def MatchEntries : Prop :=
  ∀ (j c : ℕ) (h : j + 1 + c = s), ∃ C : ℂ, C ≠ 0 ∧ ∀ x : HomE X.E (R.N j) (R.N (j + 1)),
    (S.T (Fin R.t)).entry S.ψ ν j c h 1 1 (locMat ι (ordX R (j + 1)) (ordX R j) x) =
      C * σ₀ (XiAt Ch sel mu cst j P 1 1 x)
def MatchPsi : Prop :=
  ∃ C : ℂ, C ≠ 0 ∧ ∀ (x₀ : HomE X.E (R.N s) (R.N (s + 1))) (y' : Sp X.E (R.N (s + 1))),
    (S.T (Fin R.t)).Psi 1 (locMat ι (ordX R (s + 1)) (ordX R s) x₀) (locVec ι (ordX R (s + 1)) y') =
      C * σ₀ (PsiAt Ch sel mu cst s P 1 x₀ y')
def MatchTop (hm : R.m = s + 2) : Prop :=
  ∃ C : ℂ, C ≠ 0 ∧ ∀ y' : Sp X.E (R.N (s + 1)), (∀ l, IntAt P.1 ((qOf P.1 : X.E) * y' l)) →
    ∀ (x' : HomE X.E (R.N (s + 1)) (R.N R.m - 1 + 0)) (η : Sp X.E (R.N (s + 1)) →ₗ[X.E] X.E),
      (S.T (Fin R.t)).xiTop (box (XIx (Fin R.k) (Fin R.t) (s + 1)) (1 : kˣ)) S.ψ ν (-1)
          (Submodule.Quotient.mk (locVec ι (ordX R (s + 1)) y'))
          (fromRows (locMat ι (ordZ R s hm) (ordX R (s + 1)) x')
            (Matrix.of fun (_ : Unit) => locRow ι (ordX R (s + 1)) η)) =
        C * σ₀ (PhiTop Ch mu cst.sharp s P.1 (x' ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (s + 1)))) *
          ftY sel mu cst P η y')
end Match
def Statement : Prop :=
  ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ)
    (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (P : rowSG Pr sel mu) (σ₀ : X.K →+* ℂ)
    (s : ℕ) (hm : R.m = s + 2), P.1 ∈ Pr.vGs → cst.sharp = true → Deep Ch sel mu cst P s →
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν →
  ∀ ι : X.E →+* k, IsCompletionAt P.1 ι →
  ∀ S : SymData k s R.k, Tied Ch sel mu cst P σ₀ ι S →
    MatchEntries Ch sel mu cst P σ₀ ι S ν ∧ MatchPsi Ch sel mu cst P σ₀ ι S ∧ MatchTop Ch sel mu cst P σ₀ ι S ν hm
example {E k : Type} [Field E] [Field k] (ι : E →+* k) {a : ℕ} {J : Type} [Fintype J] (e : J ≃ Fin a)
    (η : (Fin a → E) →ₗ[E] E) (y : Fin a → E) : locRow ι e η ⬝ᵥ locVec ι e y = ι (η y) := by
  rw [LinearMap.pi_apply_eq_sum_univ η y, map_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : (fun j => if e s = j then (1 : E) else 0) = Pi.single (e s) 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  simp [locRow, locVec, this, mul_comm]
example : epsSg = -1 := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.LocalOrderMatrix


