-- Prove2me | Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:15:03.807051+00:00
-- url     : https://prove2.me/theorems/60071822-da01-436d-98bb-fc1cdb93ced7
-- title:
--   Cnt Partners
-- statement:
--   Definitions and structural lemmas for Cnt Partners, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CntPartners.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
noncomputable section
open scoped Classical
namespace Formalism.MainNotions.S.Cnt
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Hyp
variable (D : D7)
def Stand (u u' : D.what₂.Word) : Prop :=
  1 ≤ D.R.rS ∧
  (Tu D u).Prime ∧ (Tu D u').Prime ∧ 3 ≤ Tu D u ∧ 3 ≤ Tu D u' ∧
  SplitsCompletely (E := D.host.E) (Tu D u) ∧ SplitsCompletely (E := D.host.E) (Tu D u') ∧
  (D.host.g 0).Prime ∧ (D.host.g 1).Prime ∧ D.host.g 0 ≠ D.host.g 1 ∧
  (∀ i, SplitsCompletely (E := D.host.E) (D.host.g i)) ∧
  Nat.Coprime (gS D) (Tu D u * Tu D u') ∧ Tu D u ≡ Tu D u' [MOD gS D]
def Hyp0 (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ) : Prop :=
  StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT ∧ StandingNumericalData D C0 ∧ 1 ≤ C0
def Hyp (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl Cg cb Cu cT CT C0 A : ℝ) : Prop :=
  let k : ℝ := D.R.k
  let m : ℝ := D.R.m
  let f : ℝ := D.R.f
  let r : ℝ := D.R.rS
  let L : ℝ := large₂.sc.L
  let T : ℝ := (D.mem u).A.T
  let T' : ℝ := (D.mem u').A.T
  Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 ∧ Stand D u u' ∧
  T' / T ≤ A ∧ T / T' ≤ A ∧
  Cl * (m ^ 6 * L) ≤ k * Real.log k ∧
  Real.log f ^ 2 ≤ A * (m ^ 2 * L) ∧ Real.log f ≤ A * r ^ 2 ∧
  ∀ τ, vand (uS D u' τ) ≤ A ^ D.R.k * vand (uS D u τ) ∧ vand (uS D u τ) ≤ A ^ D.R.k * vand (uS D u' τ)
end Hyp
section AnyLat
variable (K : Type) [Field K] [NumberField K] [StarRing K]
def stdH (j : ℕ) : (Fin j → K) →ₗ⋆[K] (Fin j → K) →ₗ[K] K :=
  LinearMap.mk₂'ₛₗ (starRingEnd K) (RingHom.id K) (fun x y => ∑ i, star (x i) * y i)
    (fun x x' y => by simp [Finset.sum_add_distrib, add_mul])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc, starRingEnd_apply])
    (fun x y y' => by simp [Finset.sum_add_distrib, mul_add])
    (fun c x y => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring))
def stdLat (j : ℕ) : Submodule (𝓞 K) (Fin j → K) :=
  Submodule.span (𝓞 K) (Set.range (fun i : Fin j => Pi.single i (1 : K)))
def massU (j : ℕ) : ℝ := Formalism.HermitianLatticesTheory.mass (stdH K j) (stdLat K j)
variable {K} {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
def IsPosDef (h : V →ₗ⋆[K] V →ₗ[K] K) : Prop :=
  ∀ τ : K →+* ℂ, ∀ x : V, x ≠ 0 → 0 < (τ (h x x)).re
abbrev discMod (h : V →ₗ⋆[K] V →ₗ[K] K) (M : Submodule (𝓞 K) V) : Type :=
  ↥(Formalism.HermitianLatticesTheory.dual h M) ⧸ M.comap (Formalism.HermitianLatticesTheory.dual h M).subtype
def DiscGen (h : V →ₗ⋆[K] V →ₗ[K] K) (M : Submodule (𝓞 K) V) (e : ℕ) : Prop :=
  ∃ s : Finset (discMod h M), s.card ≤ e ∧ Submodule.span (𝓞 K) (s : Set (discMod h M)) = ⊤
def PrimSubs (h : V →ₗ⋆[K] V →ₗ[K] K) (L : Submodule (𝓞 K) V) (j de : ℕ) : Set (Submodule (𝓞 K) V) :=
  {M₀ | IsPrimitiveSub M₀ L ∧ Module.finrank K (Submodule.span K (M₀ : Set V)) = j ∧ latDetH h M₀ = de}
def cntPrim (h : V →ₗ⋆[K] V →ₗ[K] K) (L : Submodule (𝓞 K) V) (j de : ℕ) : ℕ∞ := (PrimSubs h L j de).encard
def stabAt (h : V →ₗ⋆[K] V →ₗ[K] K) (M : Submodule (𝓞 K) V) (de : ℕ) : Set (V ≃ₗ[K] V) :=
  {γ | γ ∈ Formalism.HermitianLatticesTheory.isom h ∧ ∀ P : HeightOneSpectrum (𝓞 K), ((de : 𝓞 K) ∈ P.asIdeal) →
    (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Formalism.HermitianLatticesTheory.gmap γ M) = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal M)}
def levelIdx (h : V →ₗ⋆[K] V →ₗ[K] K) (M : Submodule (𝓞 K) V) (de : ℕ) : ℕ :=
  Nat.card (Quot (fun γ₁ γ₂ : stabAt h M de =>
    ∀ x ∈ Formalism.HermitianLatticesTheory.dual h M, ∀ P : HeightOneSpectrum (𝓞 K), ((de : 𝓞 K) ∈ P.asIdeal) →
      (haveI := P.isPrime; γ₁.1.symm (γ₂.1 x) - x ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal M)))
end AnyLat
section Local
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def pE (p : Ideal (𝓞 F)) : Ideal (𝓞 E) := Ideal.map (algebraMap (𝓞 F) (𝓞 E)) p
def eta₃ (p : Ideal (𝓞 F)) : ℤ :=
  if ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ P.comap (algebraMap (𝓞 F) (𝓞 E)) = p ∧
      Formalism.HermitianLatticesTheory.conjIdeal (K := E) P ≠ P then 1 else -1
abbrev PrimesOver (de : ℕ) : Type := {p : Ideal (𝓞 F) // p.IsMaximal ∧ ((de : 𝓞 F)) ∈ p}
def omegaF (de : ℕ) : ℕ := Nat.card (PrimesOver F de)
variable {F E} {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
def eP (h : V →ₗ⋆[E] V →ₗ[E] E) (M : Submodule (𝓞 E) V) (p : Ideal (𝓞 F)) : ℕ :=
  Nat.log (Ideal.absNorm p ^ 2)
    (Nat.card (↥(Formalism.HermitianLatticesTheory.dual h M) ⧸
      (M ⊔ pE F E p • Formalism.HermitianLatticesTheory.dual h M).comap (Formalism.HermitianLatticesTheory.dual h M).subtype))
end Local
def thP (j ep : ℕ) (eta : ℤ) (q : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (j - ep + 1) j, (1 - (eta : ℝ) ^ i * (q : ℝ) ^ (-(i : ℤ)))
def Hb (b C : ℝ) (m f : ℕ) : ℝ := b ^ (C * (m : ℝ) ^ 2 * f)
def lg2f (f : ℕ) : ℝ := Real.logb 2 (2 * f)
def cF (f : ℕ) : ℝ := 1 + lg2f f
def Xi (mass : ℕ → ℝ) (k f : ℕ) (HH NT C : ℝ) (s : ℕ) : ℝ :=
  if 2 ≤ s ∧ s ≤ k - 2 then mass s * mass (k - s) / mass k
  else if s = k - 1 ∨ s = k then (C * k) ^ (k * f) * (HH * NT) ^ (C * k) else 0
section Num
variable (D : D7)
abbrev GramM : Type := Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E
def RelZ (Z : GramM D) : Prop := ∃ p : Point D.host.E (D.R.rS + 1), IsInCell (ZhatOM Z) p
def absDl (Z : GramM D) (l : ℕ) (τ : D.what₂.Tau) : ℝ :=
  absReal D.host.rdE (embS D τ) D.R.rS l (leadMinorE Z l)
def Gz (T T' : ℝ) (Z : GramM D) (τ : D.what₂.Tau) : ℝ :=
  absDl D Z (D.R.rS + 1) τ ^ 2 - T * T' * absDl D Z D.R.rS τ ^ 2
def sizeZ (b C : ℝ) (Z : GramM D) : ℝ :=
  ∏ τ, ∏ l ∈ Finset.Icc 1 (D.R.rS + 1), max 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2))
def HHZ (b C : ℝ) (Z : GramM D) : ℝ :=
  (b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (C * (D.R.m : ℝ)) * sizeZ D b C Z ^ 4
def nV (T T' : ℝ) (Z : GramM D) (τ : D.what₂.Tau) : ℝ :=
  (Real.exp 1 * Real.pi * Gz D T T' Z τ * (gS D : ℝ) ^ (-(D.R.m : ℝ)) /
    (T * D.R.k * D.host.v)) ^ D.R.k
def NT (u : D.what₂.Word) : ℝ := ((D.mem u).A.T : ℝ) ^ D.R.f
def massS (j : ℕ) : ℝ := massU D.host.E j
def XiS (u : D.what₂.Word) (HH C : ℝ) (s : ℕ) : ℝ :=
  Xi (massS D) D.R.k D.R.f HH (NT D u) C s
end Num
section Rows
variable (D : D7)
abbrev LatV : Type := Submodule (𝓞 D.host.E) (hS D).V
abbrev FlagU (u : D.what₂.Word) : Type := LFlag (hS D) D.R.rS ((Tu D u : ℕ) : D.host.E)
def cntCl {α : Type} (X : Set α) (R : α → α → Prop) : ℕ∞ :=
  Set.encard {O : Set α | ∃ a ∈ X, O = {b | b ∈ X ∧ R a b}}
variable (Λ : LatV D)
def TEqv {T T' : D.host.E} (F : LFlag (hS D) D.R.rS T) (F' F'₂ : LFlag (hS D) D.R.rS T') : Prop :=
  ∃ n ∈ NLam Λ F, FrameEqv D n F' F'₂
def IsTermF {T T' : D.host.E} (F : LFlag (hS D) D.R.rS T) (F' : LFlag (hS D) D.R.rS T') : Prop :=
  IsTerm Λ (gS D) F F' ∧ FrameOK D Λ F'
abbrev Trip (T' : D.host.E) : Type :=
  LFlag (hS D) D.R.rS T' × LFlag (hS D) D.R.rS T' × ((hS D).V ≃ₗ[D.host.E] (hS D).V)
def PEqv {T T' : D.host.E} (F : LFlag (hS D) D.R.rS T) (p q : Trip D T') : Prop :=
  ∃ n' ∈ NLam Λ F, ∃ n'' ∈ NLam Λ F, FrameEqv D n' p.1 q.1 ∧ FrameEqv D n'' p.2.1 q.2.1 ∧
    ∀ x ∈ orth (hS D) (Xsp q.1), q.2.2 x - n'' (p.2.2 (n'.symm x)) ∈ Xsp q.2.1
def PairSet {T : D.host.E} (T' : D.host.E) (F : LFlag (hS D) D.R.rS T) (Z' Z'' : GramM D) (s : ℕ) (De : ℝ) :
    Set (Trip D T') :=
  {p | IsTermF D Λ F p.1 ∧ IsTermF D Λ F p.2.1 ∧ IsPair Λ F p.1 p.2.1 p.2.2 (gS D) ∧
    ZEquiv (ZhatL F p.1) Z' ∧ ZEquiv (ZhatL F p.2.1) Z'' ∧ s0 Λ F p.1 p.2.1 p.2.2 D.R.k = s ∧
    latDet (hS D) (Mlat Λ F p.1 p.2.1 p.2.2 (gS D)) * (iIdx Λ (gS D) F p.1 : ℝ) * (iIdx Λ (gS D) F p.2.1 : ℝ) ≤ De}
def cntPairs {T : D.host.E} (T' : D.host.E) (F : LFlag (hS D) D.R.rS T) (Z' Z'' : GramM D) (s : ℕ) (De : ℝ) : ℕ∞ :=
  cntCl (PairSet D Λ T' F Z' Z'' s De) (PEqv D Λ F)
def Partners {T T' : D.host.E} (F : LFlag (hS D) D.R.rS T) (F' : LFlag (hS D) D.R.rS T') (Z : GramM D) :
    Set (LFlag (hS D) D.R.rS T') :=
  {F'' | IsTermF D Λ F F'' ∧ IsGeneric Λ (gS D) F F'' ∧ ZEquiv (ZhatL F F'') Z ∧
    ∃ β, IsPair Λ F F' F'' β (gS D) ∧ s0 Λ F F' F'' β D.R.k = 1}
def cntPartners {T T' : D.host.E} (F : LFlag (hS D) D.R.rS T) (F' : LFlag (hS D) D.R.rS T') (Z : GramM D) : ℕ∞ :=
  cntCl (Partners D Λ F F' Z) (TEqv D Λ F)
def massRows {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (s : Finset (LatV D)) : ℝ := ∑ Λ ∈ s, wRow D F0 Λ
def MeanLe {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (s : Finset (LatV D)) (N : LatV D → ℕ∞) (B : ℝ) : Prop :=
  (∑ Λ ∈ s, ENNReal.ofReal (wRow D F0 Λ) * (N Λ : ℝ≥0∞)) ≤
    (∑ Λ ∈ s, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal B
def Wb : Submodule D.host.E (hS D).V :=
  orth (hS D) (Submodule.span D.host.E (Set.range D.sp.hypE ∪ Set.range D.sp.hypF))
structure GaugeVol where
  vol : Submodule D.host.E (hS D).V → ℝ
  volUni : ℕ → ℝ
  vol_uni : ∀ (Y : Submodule D.host.E (hS D).V) (j : ℕ) (e : Fin j → (hS D).V),
    Submodule.span D.host.E (Set.range e) = Y → (∀ a b, (hS D).hT (e a) (e b) = if a = b then 1 else 0) →
    vol Y = volUni j
end Rows
end Formalism.MainNotions.S.Cnt
end


