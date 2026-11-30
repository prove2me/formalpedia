-- Prove2me | Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:48.350949+00:00
-- url     : https://prove2.me/theorems/7e1de049-5204-5a5b-927a-929a9d989a5d
-- title:
--   Model Pushforward Fibre Degree
-- statement:
--   Definitions and structural lemmas for Model Pushforward Fibre Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ModelPushforwardFibreDegree.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_73.hex_45.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_form_avoid_primes_f8b11e5baf19
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.Xgn.ModelPushforward
noncomputable section
section Loc
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
structure Rep (φ : MRing ι R →+* L) (𝒲 : Set (Ideal (MRing ι R))) (z : L) (F G : MRing ι R) :
    Prop where
  hom : ∃ b, IsMultiHomog F b ∧ IsMultiHomog G b
  ne : φ G ≠ 0
  avoid : ∀ W ∈ 𝒲, G ∉ W
  eq : z = φ F / φ G
def loc (φ : MRing ι R →+* L) (𝒲 : Set (Ideal (MRing ι R))) : Subring L :=
  Subring.closure {z | ∃ F G, Rep φ 𝒲 z F G}
variable {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))}
omit [Fintype K] [∀ k, Fintype (ι k)] in
theorem Rep.mem {z : L} {F G : MRing ι R} (h : Rep φ 𝒲 z F G) : z ∈ loc φ 𝒲 :=
  Subring.subset_closure ⟨F, G, h⟩
omit [Fintype K] [∀ k, Fintype (ι k)] in
theorem Rep.mul (hp : ∀ W ∈ 𝒲, W.IsPrime) {z z' : L} {F G F' G' : MRing ι R} (h : Rep φ 𝒲 z F G)
    (h' : Rep φ 𝒲 z' F' G') : Rep φ 𝒲 (z * z') (F * F') (G * G') := by
  obtain ⟨b, hF, hG⟩ := h.hom
  obtain ⟨b', hF', hG'⟩ := h'.hom
  refine ⟨⟨b + b', IsWeightedHomogeneous.mul hF hF', IsWeightedHomogeneous.mul hG hG'⟩, ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero h.ne h'.ne
  · intro W hW hm
    exact ((hp W hW).mem_or_mem hm).elim (h.avoid W hW) (h'.avoid W hW)
  · rw [h.eq, h'.eq, map_mul, map_mul, div_mul_div_comm]
omit [Fintype K] [∀ k, Fintype (ι k)] in
theorem Rep.add (hp : ∀ W ∈ 𝒲, W.IsPrime) {z z' : L} {F G F' G' : MRing ι R} (h : Rep φ 𝒲 z F G)
    (h' : Rep φ 𝒲 z' F' G') : Rep φ 𝒲 (z + z') (F * G' + G * F') (G * G') := by
  obtain ⟨b, hF, hG⟩ := h.hom
  obtain ⟨b', hF', hG'⟩ := h'.hom
  refine ⟨⟨b + b', IsWeightedHomogeneous.add (IsWeightedHomogeneous.mul hF hG')
    (IsWeightedHomogeneous.mul hG hF'), IsWeightedHomogeneous.mul hG hG'⟩, (h.mul hp h').ne,
    (h.mul hp h').avoid, ?_⟩
  rw [h.eq, h'.eq, map_add, map_mul, map_mul, map_mul, div_add_div _ _ h.ne h'.ne]
omit [Fintype K] [∀ k, Fintype (ι k)] in
theorem rep_C (hp : ∀ W ∈ 𝒲, W.IsPrime) (r : R) : Rep φ 𝒲 (φ (C r)) (C r) 1 :=
  ⟨⟨0, isWeightedHomogeneous_C _ _, isWeightedHomogeneous_one _ _⟩, by simp,
    fun W hW => (Ideal.ne_top_iff_one W).mp (hp W hW).ne_top, by simp⟩
omit [Fintype K] [∀ k, Fintype (ι k)] in
theorem mem_loc (hp : ∀ W ∈ 𝒲, W.IsPrime) {z : L} : z ∈ loc φ 𝒲 ↔ ∃ F G, Rep φ 𝒲 z F G := by
  refine ⟨fun h => ?_, fun ⟨F, G, h⟩ => h.mem⟩
  induction h using Subring.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨C 0, 1, by simpa using rep_C (φ := φ) hp 0⟩
  | one => exact ⟨C 1, 1, by simpa using rep_C (φ := φ) hp 1⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, G, h⟩ := hx
    obtain ⟨F', G', h'⟩ := hy
    exact ⟨_, _, h.add hp h'⟩
  | neg x _ hx =>
    obtain ⟨F, G, h⟩ := hx
    exact ⟨_, _, by simpa using (rep_C (φ := φ) hp (-1)).mul hp h⟩
  | mul x y _ _ hx hy =>
    obtain ⟨F, G, h⟩ := hx
    obtain ⟨F', G', h'⟩ := hy
    exact ⟨_, _, h.mul hp h'⟩
omit [Fintype K] [∀ k, Fintype (ι k)] in
theorem loc_anti {𝒲' : Set (Ideal (MRing ι R))} (h : 𝒲 ⊆ 𝒲') : loc φ 𝒲' ≤ loc φ 𝒲 :=
  Subring.closure_mono fun _ ⟨F, G, hr⟩ => ⟨F, G, hr.hom, hr.ne, fun W hW => hr.avoid W (h hW), hr.eq⟩
def ffield (φ : MRing ι R →+* L) : Subfield L where
  toSubring := loc φ ∅
  inv_mem' := by
    intro z hz
    obtain ⟨F, G, h⟩ := (mem_loc (by simp)).mp hz
    by_cases hF : φ F = 0
    · have : z = 0 := by rw [h.eq, hF, zero_div]
      rw [this, inv_zero]
      exact (loc φ ∅).zero_mem
    · obtain ⟨b, hb, hb'⟩ := h.hom
      exact Rep.mem (F := G) (G := F) ⟨⟨b, hb', hb⟩, hF, by simp, by rw [h.eq, inv_div]⟩
def dehom (φ : MRing ι R →+* L) (c : ∀ k, ι k) : MRing ι R →+* L :=
  eval₂Hom (φ.comp C) fun v => φ (X v) / φ (X ⟨v.1, c v.1⟩)
structure Setup (φ : MRing ι R →+* L) (P : Ideal (MRing ι R)) (𝒲 : Set (Ideal (MRing ι R))) :
    Prop where
  mp : IsMultiProjPrime P
  ker : ∀ F b, IsMultiHomog F b → (φ F = 0 ↔ F ∈ P)
  fin : 𝒲.Finite
  mpW : ∀ W ∈ 𝒲, IsMultiProjPrime W
  le : ∀ W ∈ 𝒲, P ≤ W
variable {P : Ideal (MRing ι R)}
omit [Fintype K] [∀ k, Fintype (ι k)] in
theorem Setup.single (S : Setup φ P 𝒲) {W : Ideal (MRing ι R)} (hW : W ∈ 𝒲) : Setup φ P {W} :=
  ⟨S.mp, S.ker, Set.finite_singleton W, fun _ h => h ▸ S.mpW W hW, fun _ h => h ▸ S.le W hW⟩
omit [Fintype K] [∀ k, Fintype (ι k)] in
theorem Setup.ne (S : Setup φ P 𝒲) {W : Ideal (MRing ι R)} (hW : W ∈ 𝒲) {G : MRing ι R}
    {b : K → ℕ} (hG : IsMultiHomog G b) (hGW : G ∉ W) : φ G ≠ 0 :=
  fun h => hGW (S.le W hW ((S.ker G b hG).mp h))
omit [∀ k, Fintype (ι k)] in
theorem Setup.avoid (S : Setup φ P 𝒲) (b : K → ℕ) :
    ∃ (e : K → ℕ) (H : MRing ι R), IsMultiHomog H (b + e) ∧ φ H ≠ 0 ∧ ∀ W ∈ 𝒲, H ∉ W := by
  classical
  obtain ⟨e, H, hH, hle, hav⟩ := exists_form_avoid_primes (insert P S.fin.toFinset) (by
    intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact ⟨S.mp.isPrime, S.mp.multiHomog, S.mp.relevant⟩
    · have := S.mpW W (S.fin.mem_toFinset.mp hW)
      exact ⟨this.isPrime, this.multiHomog, this.relevant⟩) b
  obtain ⟨e', rfl⟩ := exists_add_of_le hle
  exact ⟨e', H, hH, fun h => hav P (Finset.mem_insert_self _ _) ((S.ker H _ hH).mp h),
    fun W hW => hav W (Finset.mem_insert_of_mem (S.fin.mem_toFinset.mpr hW))⟩
def qm (W : Ideal (MRing ι R)) [W.IsPrime] : MRing ι R →+* FractionRing (MRing ι R ⧸ W) :=
  (algebraMap (MRing ι R ⧸ W) _).comp (Ideal.Quotient.mk W)
def IsVan (φ : MRing ι R →+* L) (𝒲 : Set (Ideal (MRing ι R))) (W : Ideal (MRing ι R))
    (𝔪 : Ideal (loc φ 𝒲)) : Prop :=
  ∀ (z : loc φ 𝒲) F G, Rep φ 𝒲 z F G → (z ∈ 𝔪 ↔ F ∈ W)
end Loc
section Abstract
variable {L : Type} [Field L]
abbrev inclAlg {A B : Subring L} (h : A ≤ B) : Algebra A B := (Subring.inclusion h).toAlgebra
end Abstract
section Pair
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
variable {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
structure Proj (r : MRing ι₀ R →+* MRing ι R) : Prop where
  hom : ∃ τ : (K₀ → ℕ) → K → ℕ, ∀ F b, IsMultiHomog F b → IsMultiHomog (r F) (τ b)
  map_C : ∀ a, r (C a) = C a
  comap : ∀ y, IsMultiProjPrime y → IsMultiProjPrime (y.comap r)
variable {r : MRing ι₀ R →+* MRing ι R}
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K₀] [∀ k, Fintype (ι₀ k)] in
theorem Rep.proj (hr : Proj r) {𝒲₀ : Set (Ideal (MRing ι₀ R))} (h𝒲 : ∀ W ∈ 𝒲, W.comap r ∈ 𝒲₀)
    {z : L} {F G : MRing ι₀ R} (h : Rep (φ.comp r) 𝒲₀ z F G) : Rep φ 𝒲 z (r F) (r G) := by
  obtain ⟨τ, hτ⟩ := hr.hom
  obtain ⟨b, hF, hG⟩ := h.hom
  exact ⟨⟨τ b, hτ F b hF, hτ G b hG⟩, h.ne, fun W hW => h.avoid _ (h𝒲 W hW), h.eq⟩
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K₀] [∀ k, Fintype (ι₀ k)] in
theorem Proj.loc_le (hr : Proj r) {𝒲₀ : Set (Ideal (MRing ι₀ R))}
    (h𝒲 : ∀ W ∈ 𝒲, W.comap r ∈ 𝒲₀) : loc (φ.comp r) 𝒲₀ ≤ loc φ 𝒲 :=
  Subring.closure_mono fun _ ⟨_, _, h⟩ => ⟨_, _, h.proj hr h𝒲⟩
end Pair
section Transfer
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
end Transfer
section Blocks
open GroundTheory.Heights₂.Heights.FieldNumbers
variable {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] (j : K ↪ K')
  (ι' : K' → Type) [∀ k, Fintype (ι' k)]
def rr (R : Type) [CommRing R] : MRing (fun k => ι' (j k)) R →+* MRing ι' R :=
  (rename (blockIncl j ι') : MRing (fun k => ι' (j k)) R →ₐ[R] MRing ι' R).toRingHom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {j ι'} {P' : Ideal (MRing ι' O)} {d : ℕ}
open Classical in

def srd (j : K ↪ K') (W' : Ideal (MRing ι' O)) : ℕ :=
  if h : (specialIdeal W').IsPrime then haveI := h; relDeg j (specialIdeal W') else 0
end Blocks
section Main
open GroundTheory.Heights₂.Heights.FieldNumbers
variable {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] {j : K ↪ K'}
  {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {P' : Ideal (MRing ι' O)} {d : ℕ} {c : K → ℕ} {f : MRing (fun k => ι' (j k)) O}
  {W : Ideal (MRing (fun k => ι' (j k)) O)}
end Main
end
end PositivityTheory.Xgn.ModelPushforward


