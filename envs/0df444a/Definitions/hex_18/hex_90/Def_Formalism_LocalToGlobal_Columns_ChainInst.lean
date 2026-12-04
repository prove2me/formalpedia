-- Prove2me | Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
-- name    : Formalism_LocalToGlobal_Columns_ChainInst
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:14:30.639538+00:00
-- url     : https://prove2.me/theorems/1890a120-689d-506a-9bb1-6fd8419c6170
-- title:
--   Chain Inst
-- statement:
--   Definitions and structural lemmas for Chain Inst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_83.hex_0c.Thm_Formalism_L2_Col_owedC_exists_exp
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Unram
variable {X : Fields} {Pr : Primes X}
theorem ciVGs_cases {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vGs) : ∃ i : Fin 2, w ∈ Pr.vG i := by
  classical
  rcases Finset.mem_union.1 hw with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
theorem ciQOf_eq (hPr : Pr.Ok) {w : HeightOneSpectrum (𝓞 X.E)} {i : Fin 2} (hw : w ∈ Pr.vG i) : qOf w = Pr.g i :=
  hPr.vG_norm i w hw
end Unram
section Red
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Red
section Scl
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
end Scl
section Cst
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
theorem ciCard (w : HeightOneSpectrum (𝓞 X.E)) : Nat.card (𝓞 X.E ⧸ w.asIdeal) = qOf w := by
  unfold qOf
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem ciQOf_prime (hPr : Pr.Ok) {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vGs) : (qOf w).Prime := by
  obtain ⟨i, hi⟩ := ciVGs_cases hw
  rw [ciQOf_eq hPr hi]
  exact hPr.g_prime i
open Classical in

def ciPsi {SB : Finset (HeightOneSpectrum (𝓞 X.E))} (P : SB) (x : X.E) : X.K :=
  if IntAt P.1 ((qOf P.1 : X.E) * x) then psi0P Ch P.1 (redP P.1 ((qOf P.1 : X.E) * x)) else 1
open Classical in

def ciSq (P : HeightOneSpectrum (𝓞 X.E)) : X.K :=
  if h : P ∈ Pr.vGs ∧ Finite (𝓞 X.E ⧸ P.asIdeal) then
    haveI := h.2
    haveI := Fintype.ofFinite (𝓞 X.E ⧸ P.asIdeal)
    letI := Ideal.Quotient.field P.asIdeal
    gaussSum ((quadraticChar (𝓞 X.E ⧸ P.asIdeal)).ringHomComp (Int.castRingHom X.K)) (Ch.psi0 ⟨P, h.1⟩)
  else 0
def ciCst (SB : Finset (HeightOneSpectrum (𝓞 X.E))) (mq : ℕ → SB → X.K) : LocCst X SB where
  psi := ciPsi Ch
  D _ := 1
  sq P := ciSq Ch P.1
  muq := mq
  A := 1
  B := 1
  M := 1
  sharp := false
variable {Ch}
end Cst
section Grp
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Grp
section Lift
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
variable (P) in
open Classical in

def ciLift (c : 𝓞 E ⧸ P.asIdeal) : 𝓞 E :=
  if c = 0 then 0 else if c = 1 then 1 else (Ideal.Quotient.mk_surjective c).choose
variable (P) in

def ciLiftO {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin n) (Fin n) (𝓞 E) := M.map (ciLift P)
variable (P) in
def ciLiftM {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin n) (Fin n) E :=
  (algebraMap (𝓞 E) E).mapMatrix (ciLiftO P M)
def ciExtM {n : ℕ} (c : ℕ) (A : Matrix (Fin n) (Fin n) E) : Matrix (Fin (n + c)) (Fin (n + c)) E :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin c) (Fin c) E))
end Lift
section Mem
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
def ciEquiv {N : ℕ} (M M' : Matrix (Fin N) (Fin N) E) (h1 : M * M' = 1) (h2 : M' * M = 1) : Sp E N ≃ₗ[E] Sp E N :=
  LinearEquiv.ofLinear (Matrix.toLin' M) (Matrix.toLin' M') (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
end Mem
section Mem2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Mem2
section Of
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Of
section Lev
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
end Lev
section Chr
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
end Chr
section Chr1
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
theorem ciCoarse1 (x : ℕ) : coarse 9 [15] x = 1 ↔ 9 ≤ x ∧ x < 24 := by
  unfold coarse
  simp only [blkIdx]
  by_cases h1 : x < 9 <;> by_cases h2 : x - 9 < 15 <;> simp [h1, h2] <;> omega
def secondBlockIndexEquiv : Fin 15 ≃ {i : Fin 24 // coarse 9 [15] i.1 = 1} where
  toFun s := ⟨⟨9 + s.1, by have := s.2; omega⟩, (ciCoarse1 (9 + s.1)).2 ⟨by omega, by have := s.2; omega⟩⟩
  invFun i := ⟨i.1.1 - 9, by have := (ciCoarse1 _).1 i.2; omega⟩
  left_inv s := by ext; simp
  right_inv i := by
    have := (ciCoarse1 _).1 i.2
    ext
    simp
    omega
end Chr1
section Phi
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
variable (P) in

def ciPhiCond (q : ℕ) (sharp : Bool) (k₀ r t j c n : ℕ) (M : ℕ → ℕ → E) : Prop :=
  (∀ p p', p < n + c → p' < r + (j - 1) * t → IntAt P (M p p')) ∧
    (∀ p p', r + (j - 1) * t ≤ p → p < n + c → p' < r + (j - 1) * t → IntAt P (M p p' / (q : E))) ∧
    (∀ p', p' < r → redP P (M p' p') = 1 ∧ ∀ p, p' < p → p < r + (j - 1) * t → redP P (M p p') = 0) ∧
    (∀ p p', r ≤ p' → p' < r + (j - 1) * t → p < r + (j - 1) * t → (p' - r) / t < (p - r) / t → redP P (M p p') = 0) ∧
    (sharp = true → ∀ p, p < n + c → redP P (M p k₀) = if p = k₀ then 1 else 0)
end Phi
section Inst
def ciIdx {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (Q : Finset (HeightOneSpectrum (𝓞 X.E))) : ChIdx X Pr R Q where
  β j := Fin (if j ≤ 1 then 1 else 0)
  h _ _ _ := 1
  levG j _ := colLev Ch j
  levQ j _ := LevQFam.top X.E X.K (R.N j) Q
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
end Inst
section PsiInst
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
end PsiInst
section Tied
variable {X : Fields} {Pr : Primes X}
open Classical in

def ciQU (P : HeightOneSpectrum (𝓞 X.E)) : X.Eˣ := if h : (qOf P : X.E) ≠ 0 then Units.mk0 _ h else 1
open Classical in

def ciMuqG {m : ℕ} (G : ChGlob X m) (i : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) : X.K :=
  if h : ∃ (hi : i < m) (y : X.K), G.σ₀ y = ((((G.mu0 ⟨i, hi⟩).locK P (ciQU P)) : ℂˣ) : ℂ)⁻¹ then h.choose_spec.choose else 1
def ciMuq {m : ℕ} (G : ChGlob X m) (ξ : Chr X.F X.E X.K) {SB : Finset (HeightOneSpectrum (𝓞 X.E))} (j : ℕ) (P : SB) : X.K :=
  ciMuqG G (j - 1) P.1 * (((qValC ξ P.1)⁻¹ : X.Kˣ) : X.K)
variable {R : Ranks} (Ch : Chars X Pr R.m)
def ciXiUnitG (Pr : Primes X) (xi0 : X.E) : Prop :=
  ∀ i : Fin 2, ∃ b : ℤ, ¬ (Pr.g i : ℤ) ∣ b ∧ ∀ w ∈ Pr.vG i, redP w xi0 = (b : 𝓞 X.E ⧸ w.asIdeal)
def ciWeilChars {m : ℕ} (hPr : Pr.Ok) (Ch : Chars X Pr m) (ζ : {w // w ∈ Pr.vGs} → X.K) (hζ : ∀ w, ζ w ^ qOf w.1 = 1) (xi0 : X.E) :
    Chars X Pr m :=
  { Ch with psi0 := fun w => AddChar.mulShift (owedC_chr (ciQOf_prime hPr w.2) (ciCard w.1) (hζ w)) (redP w.1 xi0) }
end Tied
section InstOk
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
end InstOk
section Nd2
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)
theorem exists_root_of_unity_phase (w : {w // w ∈ (toyPrimes LL hLL).vGs}) :
    ∃ ζ : (nd2X LL hLL).K, toyComplexEmbedding LL hLL ζ = Complex.exp (2 * Real.pi * Complex.I / (qOf w.1 : ℂ)) := by
  obtain ⟨i, hi⟩ := ciVGs_cases w.2
  have hq : qOf w.1 = (toyPrimes LL hLL).g i := ciQOf_eq (examplePrimes_ok LL hLL) hi
  have hdvd : (toyPrimes LL hLL).g i ∣ nd2N := by
    fin_cases i
    · exact example_primes_dvd_level.1
    · exact example_primes_dvd_level.2.1
  have := example_enough_roots LL hLL hdvd
  have : NeZero ((toyPrimes LL hLL).g i) := ⟨((examplePrimes_ok LL hLL).g_prime i).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (CoF ndIota LL) ((toyPrimes LL hLL).g i)
  rw [hq]
  exact owedC_exists_exp (toyComplexEmbedding LL hLL) ((examplePrimes_ok LL hLL).g_prime i).ne_zero hζ
def nd2Zeta (w : {w // w ∈ (toyPrimes LL hLL).vGs}) : (nd2X LL hLL).K := (exists_root_of_unity_phase LL hLL w).choose
theorem nd2Zeta_sig (w : {w // w ∈ (toyPrimes LL hLL).vGs}) :
    toyComplexEmbedding LL hLL (nd2Zeta LL hLL w) = Complex.exp (2 * Real.pi * Complex.I / (qOf w.1 : ℂ)) :=
  (exists_root_of_unity_phase LL hLL w).choose_spec
theorem nd2Zeta_pow (w : {w // w ∈ (toyPrimes LL hLL).vGs}) : nd2Zeta LL hLL w ^ qOf w.1 = 1 := by
  apply (toyComplexEmbedding LL hLL).injective
  rw [map_pow, nd2Zeta_sig, map_one]
  exact (Complex.isPrimitiveRoot_exp _ (ciQOf_prime (examplePrimes_ok LL hLL) w.2).ne_zero).pow_eq_one
def nd2B : Fin 2 → ℤ := ![((Examples₂.H0.condN : ℕ) : ℤ) * 18, ((Examples₂.H0.condN : ℕ) : ℤ) * 768]
def nd2Xi : (nd2X LL hLL).E := -1 / hwE Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL)
def nd2ChW (h : ToyHeckeCondition LL hLL) : Chars (nd2X LL hLL) (toyPrimes LL hLL) Examples₂.R0.m :=
  ciWeilChars (examplePrimes_ok LL hLL) ((toyCharacters LL hLL).ofHecke (toyComplexEmbedding LL hLL) h.choose h.choose_spec.choose) (nd2Zeta LL hLL)
    (nd2Zeta_pow LL hLL) (nd2Xi LL hLL)
def nd2G (h : ToyHeckeCondition LL hLL) : ChGlob (nd2X LL hLL) Examples₂.R0.m := ⟨toyComplexEmbedding LL hLL, nd2Xi LL hLL, h.choose⟩
end Nd2
end Formalism.L2.Col


