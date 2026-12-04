-- Prove2me | Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:13:14.164222+00:00
-- url     : https://prove2.me/theorems/bbfe097f-8459-5f38-a74f-89c23641ed81
-- title:
--   Phi Maps And Omega Law
-- statement:
--   Definitions and structural lemmas for Phi Maps And Omega Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
import Theorems.hex_42.hex_be.Thm_GlobalTheory_LastSteps_fIdx_fPos
import Theorems.hex_b4.hex_3a.Thm_GlobalTheory_SymLevelInv_of_inv_mul
import Theorems.hex_9f.hex_4d.Thm_GlobalTheory_SymLevelInv_reduction_det
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_SymLevelInv_symIdx_cases
import Theorems.hex_8f.hex_3d.Thm_P2M_GlobalTheory_SymLevelInv_reduction_sum__7716e76d76c7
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
namespace GlobalTheory.DatumLaw
open Loc LocE
section Comb
variable {κ : Type} [CommRing κ]
def dT (A : ℕ → ℕ → κ) (a : ℕ) : κ := Matrix.det (Matrix.of fun s s' : Fin a => A s.1 s'.1)
def dB (A : ℕ → ℕ → κ) (a t : ℕ) : κ := Matrix.det (Matrix.of fun s s' : Fin t => A (a + s.1) (a + s'.1))
theorem dT_split {a t : ℕ} {A : ℕ → ℕ → κ} (hA : ∀ u l, u < t → l < a → A (a + u) l = 0) :
    dT A (a + t) = dT A a * dB A a t := by
  unfold dT dB
  rw [← Matrix.det_fromBlocks_zero₂₁ _ (Matrix.of fun (s : Fin a) (s' : Fin t) => A s.1 (a + s'.1)),
    ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  congr 1
  ext (s | s) (s' | s')
  · simp
  · simp
  · simpa using hA _ _ s.2 s'.2
  · simp
def Zs (k rS r p p' : ℕ) : Prop := r ≤ p ∨ symIdx k rS p' < symIdx k rS p ∨ (p' = k + rS ∧ p < k)
def Pat (k rS r t a : ℕ) (A : ℕ → ℕ → κ) : Prop :=
  (∀ p', p' < r → A p' p' = 1 ∧ ∀ p, p < a → p ≠ p' → Zs k rS r p p' → A p p' = 0) ∧
    (∀ p p', r ≤ p' → p' < a → p < a → (p' - r) / t < (p - r) / t → A p p' = 0)
theorem zs_trans {k rS r p s p' : ℕ} (hr : k + rS ≤ r) (h1 : s ≠ p') (h2 : ¬ Zs k rS r s p') (h3 : p ≠ s)
    (h4 : ¬ Zs k rS r p s) : p ≠ p' ∧ ¬ Zs k rS r p p' := by
  have e1 := SymLevelInv.symIdx_cases k rS p
  have e2 := SymLevelInv.symIdx_cases k rS s
  have e3 := SymLevelInv.symIdx_cases k rS p'
  unfold Zs at *
  constructor <;> omega
variable {k rS r t a : ℕ} {A B C : ℕ → ℕ → κ}
theorem Pat.term (hA : Pat k rS r t a A) (hB : Pat k rS r t a B) {p s p' : ℕ} (hp : p < a) (hs : s < a) (hp' : p' < r)
    (h1 : s ≠ p') (h : ¬ Zs k rS r s p' → p ≠ s ∧ Zs k rS r p s) : A p s * B s p' = 0 := by
  by_cases hz : Zs k rS r s p'
  · rw [(hB.1 p' hp').2 s hs h1 hz, mul_zero]
  · have hsr : s < r := by
      by_contra hh
      exact hz (Or.inl (by omega))
    rw [(hA.1 s hsr).2 p hp (h hz).1 (h hz).2, zero_mul]
theorem Pat.mul (hr : k + rS ≤ r) (ha : r ≤ a) (hA : Pat k rS r t a A) (hB : Pat k rS r t a B)
    (hC : ∀ p p', p < a → p' < a → C p p' = ∑ l ∈ Finset.range a, A p l * B l p') : Pat k rS r t a C := by
  refine ⟨fun p' hp' => ⟨?_, fun p hp hne hz => ?_⟩, fun p p' h1 h2 h3 h4 => ?_⟩
  · rw [hC _ _ (by omega) (by omega), Finset.sum_eq_single p', (hA.1 p' hp').1, (hB.1 p' hp').1, one_mul]
    · intro s hs hne
      refine hA.term hB (by omega) (Finset.mem_range.1 hs) hp' hne fun hz => ⟨hne.symm, ?_⟩
      by_contra h4
      exact (zs_trans hr hne hz hne.symm h4).1 rfl
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [hC _ _ hp (by omega)]
    refine Finset.sum_eq_zero fun s hs => ?_
    by_cases h1 : s = p'
    · rw [h1, (hA.1 p' hp').2 p hp hne hz, zero_mul]
    · refine hA.term hB hp (Finset.mem_range.1 hs) hp' h1 fun hz' => ?_
      have h3 : p ≠ s := fun h => hz' (h ▸ hz)
      refine ⟨h3, ?_⟩
      by_contra h4
      exact (zs_trans hr h1 hz' h3 h4).2 hz
  · rw [hC _ _ h3 h2]
    have hpr : r ≤ p := by
      by_contra hh
      rw [show p - r = 0 by omega, Nat.zero_div] at h4
      exact absurd h4 (Nat.not_lt_zero _)
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_range] at hs
    by_cases hsr : s < r
    · rw [(hA.1 s hsr).2 p h3 (by omega) (Or.inl hpr), zero_mul]
    · by_cases h5 : (s - r) / t < (p - r) / t
      · rw [hA.2 p s (by omega) hs h3 h5, zero_mul]
      · rw [hB.2 s p' h1 h2 hs (by omega), mul_zero]
variable {K : Type} [Field K]
open Classical in

def ext0 (χ : κˣ →* Kˣ) (a : κ) : K := if h : IsUnit a then ((χ h.unit : Kˣ) : K) else 0
def lamF (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) (k r t j : ℕ) (A : ℕ → ℕ → κ) : K :=
  ψ (∑ i ∈ Finset.range (k - 1), A i (i + 1) + ∑ i ∈ Finset.range (r - k - 1), A (k + i) (k + i + 1)) *
    ∏ i ∈ Finset.range j, ext0 (χ i) (dB A (r + i * t) t)
end Comb
section Mat
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
theorem q_ne : (qOf P : E) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  exact fun h0 => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
theorem of_div {a : E} (h : IntAt P (a / (qOf P : E))) : IntAt P a ∧ redP P a = 0 := by
  refine SymLevelInv.of_inv_mul P (q := qOf P) (Nat.cast_ne_zero.1 (q_ne (E := E) (P := P)))
    (Ideal.absNorm_mem P.asIdeal) ?_
  rwa [mul_comm, ← div_eq_mul_inv]
variable (P) in

def red (M : ℕ → ℕ → E) : ℕ → ℕ → 𝓞 E ⧸ P.asIdeal := fun p p' => redP P (M p p')
variable (P) in

def IntM (b a : ℕ) (M : ℕ → ℕ → E) : Prop := ∀ p p', p < b → p' < a → IntAt P (M p p')
def IsMul (n : ℕ) (A B C : ℕ → ℕ → E) : Prop := ∀ p p', C p p' = ∑ l ∈ Finset.range n, A p l * B l p'
variable {a b n : ℕ} {A B C : ℕ → ℕ → E}
theorem IsMul.red (h : IsMul n A B C) (hA : IntM P b n A) (hB : IntM P n a B) {p p' : ℕ} (hp : p < b) (hp' : p' < a) :
    red P C p p' = ∑ l ∈ Finset.range n, red P A p l * red P B l p' := by
  unfold DatumLaw.red
  rw [h, SymLevelInv.reduction_sum₂ P _ _ fun l hl =>
    (hA p l hp (Finset.mem_range.1 hl)).mul (hB l p' (Finset.mem_range.1 hl) hp')]
  exact Finset.sum_congr rfl fun l hl =>
    reduction_mul (hA p l hp (Finset.mem_range.1 hl)) (hB l p' (Finset.mem_range.1 hl) hp')
theorem reduction_leadingMinor {t : ℕ} (hA : IntM P b a A) (h1 : t ≤ b) (h2 : t ≤ a) : redP P (dT A t) = dT (red P A) t :=
  SymLevelInv.reduction_det P _ fun u u' => hA _ _ (by have := u.2; omega) (by have := u'.2; omega)
variable (P) in

def SuppQ (r b a : ℕ) (M : ℕ → ℕ → E) : Prop :=
  IntM P b a M ∧ ∀ p p', r ≤ p → p < b → p' < r → IntAt P (M p p' / (qOf P : E))
theorem SuppQ.det {r t : ℕ} (hA : SuppQ P r (r + t) (r + t) A) :
    redP P (dT A (r + t)) = dT (red P A) r * dB (red P A) r t := by
  rw [reduction_leadingMinor hA.1 le_rfl le_rfl]
  exact dT_split fun u l hu hl => (of_div (hA.2 _ _ (by omega) (by omega) hl)).2
variable (P) in

def SuppG (k rS r t b a : ℕ) (M : ℕ → ℕ → E) : Prop :=
  IntM P b a M ∧ (∀ p p', a ≤ p → p < b → p' < a → IntAt P (M p p' / (qOf P : E))) ∧ Pat k rS r t a (red P M)
variable (P) in

def LevG (k rS r t n : ℕ) (M : ℕ → ℕ → E) : Prop :=
  IntM P n n M ∧
    (∀ p', p' < r → redP P (M p' p') = 1 ∧ ∀ p, p < n → p ≠ p' → Zs k rS r p p' → redP P (M p p') = 0) ∧
    ∀ i p p', r + i * t ≤ p → p < n → p' < r + i * t → IntAt P (M p p' / (qOf P : E))
variable {k rS r t : ℕ}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
def valG (k r t i : ℕ) (M : ℕ → ℕ → E) : K := lamGvS ψ χ k r t i M * (unitV (χ i) (dT M (r + i * t)))⁻¹
end Mat
section Ent
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
theorem fIdx_lt {k₀ c n p : ℕ} (hk : k₀ ≤ n) (hp : p < n + c) : fIdx k₀ c n p < n + c ∧ fPos k₀ c n (fIdx k₀ c n p) = p := by
  unfold fIdx fPos
  split_ifs <;> omega
def fPerm {k₀ n : ℕ} (c : ℕ) (hk : k₀ ≤ n) : Equiv.Perm (Fin (n + c)) where
  toFun p := ⟨fIdx k₀ c n p.1, (fIdx_lt hk p.2).1⟩
  invFun l := ⟨fPos k₀ c n l.1, (LastSteps.fIdx_fPos hk l.2).1⟩
  left_inv p := Fin.ext (fIdx_lt hk p.2).2
  right_inv l := Fin.ext (LastSteps.fIdx_fPos hk l.2).2
variable (E) in

def bv (q k₀ n c : ℕ) (ex : ℕ → ℕ) (s : ℕ) : Sp E (n + c) :=
  ((q : E) ^ scE n ex (fIdx k₀ c n s)) • eN E (n + c) (fIdx k₀ c n s)
def co (q k₀ n c : ℕ) (ex : ℕ → ℕ) (v : Sp E (n + c)) (p : ℕ) : E :=
  ((q : E) ^ scE n ex (fIdx k₀ c n p))⁻¹ * atN v (fIdx k₀ c n p)
variable (P) in

def midL (k₀ n c : ℕ) (ex : ℕ → ℕ) (D : ℕ → Prop) [DecidablePred D] : Submodule (𝓞 E) (Sp E (n + c)) :=
  sclLat P (qOf P) (n + c) fun l => scE n ex l + if D (fPos k₀ c n l) then 1 else 0
variable {k₀ n c : ℕ} {ex : ℕ → ℕ}
end Ent
section Laws
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
  {k₀ k₁ rS r t i c' n' c n : ℕ}
open Classical in

def PhiM (k₀ k₁ rS r t i c' n' c n : ℕ) : SF E K (n' + c') (n + c) := fun x =>
  if SuppG P k₁ rS r t (n + c) (r + i * t) (entB (qOf P) k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x) then
    valG ψ χ k₁ r t i (entB (qOf P) k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x) else 0
end Laws
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu))
end Chain
end GlobalTheory.DatumLaw
end


