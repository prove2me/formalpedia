-- Prove2me | Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
-- name    : Formalism_SharpRestriction_Divisibility_JumpSets
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:18:33.13498+00:00
-- url     : https://prove2.me/theorems/e2686f4e-39e9-54a5-b7b6-215172f635e7
-- title:
--   Jump Sets
-- statement:
--   Definitions and structural lemmas for Jump Sets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
namespace Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain
def maxVal (l n : ℕ) : ℕ := (Finset.range (n + 1)).sup fun i => (Nat.choose n i).factorization l
def posPairs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2
def Uv {N : ℕ} (lam : DomWeight N) : Fin N → ℤ := fun i => lam.w i + ((N : ℤ) - 1 - (i : ℤ))
def eF {N : ℕ} (l : ℕ) (lam : DomWeight N) : ℕ :=
  ∑ p ∈ posPairs N, maxVal l (Uv lam p.1 - Uv lam p.2 - 1).toNat
def ePart {N : ℕ} (l : ℕ) (lam : DomWeight N) (P : Fin N × Fin N → Prop) [DecidablePred P] : ℕ :=
  ∑ p ∈ (posPairs N).filter P, maxVal l (Uv lam p.1 - Uv lam p.2 - 1).toNat
def eCl {N : ℕ} (l : ℕ) (lam : DomWeight N) (a : ℕ) : ℕ := ePart l lam fun p => (p.2 : ℕ) < a
def eRest {N : ℕ} (l : ℕ) (lam : DomWeight N) (a : ℕ) : ℕ := ePart l lam fun p => a ≤ (p.1 : ℕ)
def eCross {N : ℕ} (l : ℕ) (lam : DomWeight N) (a : ℕ) : ℕ := ePart l lam fun p => (p.1 : ℕ) < a ∧ a ≤ (p.2 : ℕ)
def primeTo (l : ℕ) : Submonoid ℤ where
  carrier := {n | IsCoprime n (l : ℤ)}
  one_mem' := isCoprime_one_left
  mul_mem' := fun ha hb => IsCoprime.mul_left ha hb
abbrev Zl (l : ℕ) : Type := Localization (primeTo l)
def ex {N : ℕ} (l : ℕ) (lam : DomWeight N) : ℕ :=
  sInf {J : ℕ | ∀ f ∈ nablaSq (Zl l) N lam, ((l : Zl l) ^ J) • f ∈ delSq (Zl l) N lam}
def restr {N : ℕ} (lam : DomWeight N) (a n : ℕ) (h : a + n ≤ N) : DomWeight n where
  w := fun i => lam.w ⟨a + i, by omega⟩
  anti := by
    intro i j hij
    apply lam.anti
    show a + (i : ℕ) ≤ a + (j : ℕ)
    have : (i : ℕ) ≤ j := hij
    omega
def topRows {N : ℕ} (lam : DomWeight N) (a : ℕ) : DomWeight (min a N) :=
  restr lam 0 (min a N) (by omega)
def botRows {N : ℕ} (lam : DomWeight N) (a : ℕ) : DomWeight (N - a) :=
  restr lam (min a N) (N - a) (by omega)
def RowsWidth {N : ℕ} (U : Fin N → ℤ) (a : ℕ) (w : ℤ) : Prop :=
  ∃ lo : ℤ, ∀ i : Fin N, a ≤ (i : ℕ) → lo ≤ U i ∧ U i ≤ lo + w
def Width {N : ℕ} (U : Fin N → ℤ) (w : ℝ) : Prop :=
  ∃ lo : ℝ, ∀ i : Fin N, lo ≤ (U i : ℝ) ∧ (U i : ℝ) ≤ lo + w
def kap (h l : ℕ) : ℕ := h / (l - 1)
structure ShapeData where
  j : ℕ
  q : ℕ
  xm : ℤ
  xp : ℤ
  maxB : ℤ
def HasShape {N : ℕ} (kc t m : ℕ) (U : Fin N → ℤ) (sh : ShapeData) : Prop :=
  kc + sh.j + t + sh.q = N ∧ sh.j + sh.q ≤ m ∧
  (∀ i : Fin N, (i : ℕ) < kc → sh.xm ≤ U i ∧ U i ≤ sh.xp) ∧
  (∀ i : Fin N, kc + sh.j ≤ (i : ℕ) → (i : ℕ) < kc + sh.j + t →
    U i = sh.maxB - ((i : ℕ) - (kc + sh.j) : ℕ))
def Tight {N : ℕ} (kc : ℕ) (U : Fin N → ℤ) (sh : ShapeData) : Prop :=
  ∀ i : Fin N, ((i : ℕ) = 0 → 0 < kc → U i = sh.xp) ∧ ((i : ℕ) + 1 = kc → U i = sh.xm)
def tightSh {N : ℕ} (kc : ℕ) (U : Fin N → ℤ) (sh : ShapeData) : ShapeData :=
  { sh with
    xp := if h : 0 < N then U ⟨0, h⟩ else sh.xp
    xm := if h : kc - 1 < N then U ⟨kc - 1, h⟩ else sh.xm }
def IsLow (kc t : ℕ) (sh : ShapeData) (i : ℕ) : Prop :=
  kc ≤ i ∧ ¬ (kc + sh.j ≤ i ∧ i < kc + sh.j + t)
def blockSet (t : ℕ) (maxB : ℤ) : Finset ℤ := (Finset.range t).image fun s : ℕ => maxB - (s : ℤ)
def mwOf (Us Bs : Finset ℤ) (lo hi : ℤ) (l κ : ℕ) : ℕ := by
  classical
  exact ((Us \ Bs).filter fun u => ∃ x ∈ Finset.Icc (lo - κ) (hi + κ), (l : ℤ) ∣ u - x).card
def Il (xm xp maxB : ℤ) (l : ℕ) : ℝ := by
  classical
  exact if ∃ y ∈ Finset.Icc xm xp, (l : ℤ) ∣ y - maxB then 1 else 0
def d0 (xm maxB : ℤ) (l : ℕ) : ℕ := sInf {d : ℕ | 1 ≤ d ∧ (l : ℤ) ∣ xm - (d : ℤ) - maxB}
def embG (D : D7) (τ : D.what₂.Tau) : D.R.GG := DV.toGG D (Sum.inl τ)
def wAt {D : D7} (h : ℕ) (u : D.what₂.Tau → ℤ) : DV.EmbC D → ℤ
  | Sum.inl τ => u τ
  | Sum.inr τ => (h : ℤ) - u τ
def epE {D : D7} (e : Bool) (σ : DV.EmbC D) : DV.EmbC D := if e then σ.swap else σ
def prevE (D : D7) (l : ℕ) (σ : DV.EmbC D) : DV.EmbC D := DV.frobEmb D l 1 σ
def mwE (D : D7) (t h l : ℕ) (U : D.what₂.Tau → Fin D.R.nV → ℤ) (sh : D.what₂.Tau → ShapeData) :
    DV.EmbC D → ℕ
  | Sum.inl τ =>
      mwOf (Finset.univ.image (U τ)) (blockSet t (sh τ).maxB) ((sh τ).maxB - t + 1) (sh τ).maxB l
        (kap h l)
  | Sum.inr τ =>
      mwOf (Finset.univ.image fun i => (h : ℤ) - U τ i)
        ((blockSet t (sh τ).maxB).image fun x => (h : ℤ) - x)
        ((h : ℤ) - (sh τ).maxB) ((h : ℤ) - (sh τ).maxB + t - 1) l (kap h l)
def mw (D : D7) (t h l : ℕ) (U : D.what₂.Tau → Fin D.R.nV → ℤ) (sh : D.what₂.Tau → ShapeData)
    (τ : D.what₂.Tau) : ℕ := mwE D t h l U sh (Sum.inl τ)
def mwF (D : D7) (t h l : ℕ) (U : D.what₂.Tau → Fin D.R.nV → ℤ) (sh : D.what₂.Tau → ShapeData)
    (τ : D.what₂.Tau) : ℕ := mwE D t h l U sh (prevE D l (Sum.inl τ))
abbrev AmbT (R : Type) [CommRing R] (ι : Type) (N : ℕ) : Type :=
  PiTensorProduct R (fun _ : ι => MvPolynomial (Fin N × Fin N) R)
def tensSub {R : Type} [CommRing R] {ι : Type} {N : ℕ}
    (A : ι → Submodule R (MvPolynomial (Fin N × Fin N) R)) : Submodule R (AmbT R ι N) :=
  LinearMap.range (PiTensorProduct.map fun i => (A i).subtype)
def kCl (D : D7) : ℕ := D.R.k - 1
abbrev Cg (R : Type) [CommRing R] (ι : Type) (N : ℕ) : Type := (ι → GL (Fin N) R) × Rˣ
abbrev GE (D : D7) : Type := D.nd.Om ≃ₐ[D.host.E] D.nd.Om
abbrev Ob (l : ℕ) [Fact l.Prime] : ValuationSubring (Om l) :=
  (Valued.v (R := Om l) (Γ₀ := NNReal)).valuationSubring
abbrev kb (l : ℕ) [Fact l.Prime] : Type := IsLocalRing.ResidueField (Ob l)
abbrev ResRep (D : D7) (l : ℕ) [Fact l.Prime] : Type := GE D → Polynomial (kb l)
def cpol {D : D7} {l : ℕ} [Fact l.Prime] {n : ℕ} (ρ : GE D →* GL (Fin n) (kb l)) : ResRep D l :=
  fun g => ((ρ g : GL (Fin n) (kb l)) : Matrix (Fin n) (Fin n) (kb l)).charpoly
def redR {D : D7} {l : ℕ} [Fact l.Prime] {n : ℕ} (r : GE D →* GL (Fin n) (Ob l)) :
    GE D →* GL (Fin n) (kb l) :=
  (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ob l))).comp r
abbrev DecW (D : D7) (w : HeightOneSpectrum (𝓞 D.host.E)) : Subgroup (GE D) :=
  ReciprocityTheory.Gal.Dec (F := D.host.E) (D.nd.plOm.1 w)
abbrev ResRepW (D : D7) (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 D.host.E)) : Type :=
  ↥(DecW D w) → Polynomial (kb l)
def cpolW {D : D7} {l : ℕ} [Fact l.Prime] {w : HeightOneSpectrum (𝓞 D.host.E)} {n : ℕ}
    (ρ : ↥(DecW D w) →* GL (Fin n) (kb l)) : ResRepW D l w :=
  fun g => ((ρ g : GL (Fin n) (kb l)) : Matrix (Fin n) (Fin n) (kb l)).charpoly
def redW {D : D7} {l : ℕ} [Fact l.Prime] {w : HeightOneSpectrum (𝓞 D.host.E)} {n : ℕ}
    (r : ↥(DecW D w) →* GL (Fin n) (Ob l)) : ↥(DecW D w) →* GL (Fin n) (kb l) :=
  (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ob l))).comp r
def JumpsAre {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) {n : ℕ} (u : Fin n → ℤ) : Prop :=
  ∀ a : ℤ, Module.finrank ↥LL.1 ↥(Formalism.WeaklyAdmissibleFiltrations.FildR (P.PD K) T.ρ τ a) =
    Module.finrank ↥LL.1 ↥(Formalism.WeaklyAdmissibleFiltrations.FildR (P.PD K) T.ρ τ (a + 1)) +
      (Finset.univ.filter fun i => u i = a).card
structure Prov (D : D7) where

  O : ℕ → Type
  [instO : ∀ l, CommRing (O l)]
  [domO : ∀ l, IsDomain (O l)]
  [dvrO : ∀ l, IsDiscreteValuationRing (O l)]
  [czO : ∀ l, CharZero (O l)]
  [algZ : ∀ (l : ℕ) [Fact l.Prime], Algebra ℤ_[l] (O l)]
  [topO : ∀ l, TopologicalSpace (O l)]

  l_mem : ∀ l, l.Prime → ((l : ℕ) : O l) ∈ IsLocalRing.maximalIdeal (O l)

  fin_l : ∀ l, l.Prime → Finite (O l ⧸ Ideal.span {((l : ℕ) : O l)})

  Gf : Type
  [instGf : Group Gf]
  Gam : Subgroup Gf

  gamE : Gam →* GL (Fin D.R.nV) D.host.E
  gamE_inj : Function.Injective gamE

  Lev : ℕ → Type

  hyp : ∀ l, Lev l → Prop
  Kl : ∀ l, Lev l → Subgroup Gf

  fin_class : ∀ l (c : Lev l), Finite (ClassSet Gam (Kl l c))

  fin_stab : ∀ l (c : Lev l) (g : Gf), (stabAt Gam (Kl l c) g).Finite

  kapK : ∀ l (c : Lev l), Kl l c →* (D.what₂.Tau → GL (Fin D.R.nV) (O l))

  typ : ∀ l (c : Lev l), Kl l c →* (O l)ˣ

  cf : ∀ l (_lam : D.what₂.Tau → DomWeight D.R.nV),
    Representation (O l) (Cg (O l) D.what₂.Tau D.R.nV) (AmbT (O l) D.what₂.Tau D.R.nV)

  cf_def : ∀ l (lam : D.what₂.Tau → DomWeight D.R.nV) (γ : Cg (O l) D.what₂.Tau D.R.nV)
    (x : D.what₂.Tau → MvPolynomial (Fin D.R.nV × Fin D.R.nV) (O l)),
    cf l lam γ (PiTensorProduct.tprod (O l) x) =
      ((γ.2 : (O l)ˣ) : O l) •
        PiTensorProduct.tprod (O l) (fun τ => roundAct (O l) D.R.nV (lam τ) (γ.1 τ) (x τ))

  Hk : ∀ l, Lev l → Type
  [instHk : ∀ l c, CommRing (Hk l c)]
  [algHk : ∀ l c, Algebra (O l) (Hk l c)]
  [modHk : ∀ l c (A : Type) [AddCommGroup A] [Module (O l) A]
    (ρ : Representation (O l) (Cg (O l) D.what₂.Tau D.R.nV) A),
    Module (Hk l c) (AMFK (O l) Gam (Kl l c) (MonoidHom.comp ρ ((kapK l c).prod (typ l c))))]
  [towHk : ∀ l c (A : Type) [AddCommGroup A] [Module (O l) A]
    (ρ : Representation (O l) (Cg (O l) D.what₂.Tau D.R.nV) A),
    IsScalarTower (O l) (Hk l c)
      (AMFK (O l) Gam (Kl l c) (MonoidHom.comp ρ ((kapK l c).prod (typ l c))))]

  hk_transl : ∀ l (c : Lev l) (T : Hk l c), ∃ el : Gf →₀ O l,
    ∀ (A : Type) [AddCommGroup A] [Module (O l) A]
      (ρ : Representation (O l) (Cg (O l) D.what₂.Tau D.R.nV) A)
      (f : AMFK (O l) Gam (Kl l c) (MonoidHom.comp ρ ((kapK l c).prod (typ l c)))) (g : Gf),
      ((T • f : AMFK (O l) Gam (Kl l c) (MonoidHom.comp ρ ((kapK l c).prod (typ l c)))) : Gf → A) g =
        el.sum fun x a => a • (f : Gf → A) (g * x)

  bw : ∀ (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 D.host.E)), w ∈ placesOver D.host.E l →
    LocBridge l D.host.E D.nd.Om (ReciprocityTheory.Gal.Dec (F := D.host.E) (D.nd.plOm.1 w)) (O l)

  iota : ∀ (l : ℕ) [Fact l.Prime], D.host.E →+* Om l

  ep : ℕ → Bool

  attached : ∀ (l : ℕ) [Fact l.Prime] (_h : ℕ) (c : Lev l), Ideal (Hk l c) → ResRep D l → Prop
attribute [instance] Prov.instO Prov.domO Prov.dvrO Prov.czO Prov.algZ Prov.topO Prov.instGf Prov.instHk Prov.algHk
  Prov.modHk Prov.towHk
variable {D : D7}
abbrev piK (X : Prov D) (l : ℕ) (c : X.Lev l) : X.Kl l c →* Cg (X.O l) D.what₂.Tau D.R.nV :=
  (X.kapK l c).prod (X.typ l c)
abbrev rho (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV) :
    Representation (X.O l) (X.Kl l c) (AmbT (X.O l) D.what₂.Tau D.R.nV) :=
  MonoidHom.comp (X.cf l lam) (piK X l c)
abbrev Frm (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV) :
    Submodule (X.O l) (X.Gf → AmbT (X.O l) D.what₂.Tau D.R.nV) :=
  AMFK (X.O l) X.Gam (X.Kl l c) (rho X l c lam)
def formsSub (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV)
    (U : Submodule (X.O l) (AmbT (X.O l) D.what₂.Tau D.R.nV)) :
    Submodule (X.Hk l c) (Frm X l c lam) where
  carrier := {f | ∀ g, (f : X.Gf → AmbT (X.O l) D.what₂.Tau D.R.nV) g ∈ U}
  add_mem' := by
    intro a b ha hb g
    exact add_mem (ha g) (hb g)
  zero_mem' := by
    intro g
    exact zero_mem _
  smul_mem' := by
    intro T f hf g
    obtain ⟨el, hel⟩ := X.hk_transl l c T
    rw [hel _ (X.cf l lam) f g]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hf _)
def MNsub (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV) :
    Submodule (X.Hk l c) (Frm X l c lam) :=
  formsSub X l c lam (tensSub fun τ => nablaSq (X.O l) D.R.nV (lam τ))
def MDsub (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV) :
    Submodule (X.Hk l c) (Frm X l c lam) :=
  formsSub X l c lam (tensSub fun τ => delSq (X.O l) D.R.nV (lam τ))
def MN (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV) :
    Set (Frm X l c lam) := (MNsub X l c lam : Set (Frm X l c lam))
def MD (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV) :
    Set (Frm X l c lam) := (MDsub X l c lam : Set (Frm X l c lam))
def locSet {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (S : Submonoid T) (N : Set M) :
    Set (LocalizedModule S M) :=
  {y | ∃ x ∈ N, ∃ s : S, LocalizedModule.mk x s = y}
def Incl (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV)
    (mt : Ideal (X.Hk l c)) [mt.IsPrime] (J : ℕ) : Prop :=
  ∀ y ∈ locSet mt.primeCompl (MN X l c lam),
    (algebraMap (X.O l) (X.Hk l c) (((l : ℕ) : X.O l) ^ J)) • y ∈ locSet mt.primeCompl (MD X l c lam)
def idxZ (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV)
    (mt : Ideal (X.Hk l c)) [mt.IsPrime] (Z : Submodule (X.Hk l c) (Frm X l c lam)) : ℕ :=
  ((Z ⊓ MDsub X l c lam).localized mt.primeCompl).toAddSubgroup.relIndex
    ((Z ⊓ MNsub X l c lam).localized mt.primeCompl).toAddSubgroup
def rankZ (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV)
    (Z : Submodule (X.Hk l c) (Frm X l c lam)) : ℕ :=
  Module.finrank (X.O l) ((Z ⊓ MNsub X l c lam).restrictScalars (X.O l))
def JA (D : D7) (l : ℕ) (lam : D.what₂.Tau → DomWeight D.R.nV) : ℕ := ∑ τ, ex l (lam τ)
def RealisesW (X : Prov D) (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E l) (LL : FinExt l)
    (T : LocLat ↥(GK (X.bw l w hw).Kw) ℚ_[l] ↥LL.1 ↥(OL LL)) {n : ℕ} (r : ↥(DecW D w) →* GL (Fin n) (Ob l)) : Prop :=
  ∃ b : Fin n → T.V, LinearIndependent ↥LL.1 b ∧ T.L.T = Submodule.span ↥(OL LL) (Set.range b) ∧
    ∀ (g : ↥(DecW D w)) (j : Fin n), ∃ c : Fin n → ↥(OL LL),
      (∀ i, (((c i : ↥(OL LL)) : ↥LL.1) : Om l) =
        (((r g : GL (Fin n) (Ob l)) : Matrix (Fin n) (Fin n) (Ob l)) i j : Om l)) ∧
      T.ρ ((X.bw l w hw).e g) (b j) = ∑ i, c i • b i
def OverE (X : Prov D) (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E l) (LL : FinExt l) (σ : DV.EmbC D)
    (τ : ↥(X.bw l w hw).Kw.1 →ₐ[ℚ_[l]] ↥LL.1) : Prop :=
  ∀ x : D.host.E,
    ((τ ⟨(X.bw l w hw).j (algebraMap D.host.E D.nd.Om x), (X.bw l w hw).j_E x⟩ : ↥LL.1) : Om l) =
      X.iota l (D.host.sigmaOf (DV.toGG D σ) x)
def AtW (X : Prov D) (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E l) (σ : DV.EmbC D) : Prop :=
  ∃ (LL : FinExt l) (τ : ↥(X.bw l w hw).Kw.1 →ₐ[ℚ_[l]] ↥LL.1), OverE X l w hw LL σ τ
def CrysAt (X : Prov D) (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E l) {n : ℕ} (r : ↥(DecW D w) →* GL (Fin n) (Ob l))
    (Wt : DV.EmbC D → Fin n → ℤ) : Prop :=
  ∃ (LL : FinExt l) (_ : CaseA (X.bw l w hw).Kw LL)
    (T : LocLat ↥(GK (X.bw l w hw).Kw) ℚ_[l] ↥LL.1 ↥(OL LL)),
    RealisesW X l w hw LL T r ∧ Formalism.WeaklyAdmissibleFiltrations.IsCrys ((D.loc l).PD (X.bw l w hw).Kw) T.ρ ∧
    ∀ σ τ, OverE X l w hw LL σ τ → JumpsAre (D.loc l) T τ (Wt σ)
def crysRepE (X : Prov D) (l : ℕ) [Fact l.Prime] {n : ℕ} (Wt : DV.EmbC D → Fin n → ℤ) :
    Set (ResRep D l) :=
  {P | ∃ r : GE D →* GL (Fin n) (Ob l), P = cpol (redR r) ∧
    ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E l),
      CrysAt X l w hw (r.comp (DecW D w).subtype) Wt}
def crysRepW (X : Prov D) (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E l) {n : ℕ} (Wt : DV.EmbC D → Fin n → ℤ) : Set (ResRepW D l w) :=
  {P | ∃ r : ↥(DecW D w) →* GL (Fin n) (Ob l), P = cpolW (redW r) ∧ CrysAt X l w hw r Wt}
def crysCharW (X : Prov D) (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E l) (s : DV.EmbC D → ℤ) : Set (ResRepW D l w) :=
  crysRepW X l w hw (n := 1) (fun σ _ => s σ)
def crysRep (X : Prov D) (l : ℕ) [Fact l.Prime] (h : ℕ) {n : ℕ} (U' : D.what₂.Tau → Fin n → ℤ) :
    Set (ResRep D l) :=
  crysRepE X l (fun σ i => wAt h (fun t => U' t i) (epE (X.ep l) σ))
def crysChar (X : Prov D) (l : ℕ) [Fact l.Prime] (s : DV.EmbC D → ℤ) : Set (ResRep D l) :=
  crysRepE X l (n := 1) (fun σ _ => s σ)
def blockE (D : D7) (h : ℕ) (sh : D.what₂.Tau → ShapeData) : DV.EmbC D → Finset ℤ
  | Sum.inl τ => blockSet D.R.t (sh τ).maxB
  | Sum.inr τ => (blockSet D.R.t (sh τ).maxB).image fun x => (h : ℤ) - x
def BlockAt (X : Prov D) (l : ℕ) [Fact l.Prime] (h : ℕ) (sh : D.what₂.Tau → ShapeData) (rm : ResRep D l) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E l),
    ∃ (rb : ↥(DecW D w) →* GL (Fin D.R.r) (kb l)) (ch : Fin D.R.t → ResRepW D l w)
      (sB : Fin D.R.t → DV.EmbC D → ℤ),
      (∀ σ, AtW X l w hw σ → Finset.univ.image (fun s => sB s σ) = blockE D h sh (epE (X.ep l) σ)) ∧
      (∀ s, ch s ∈ crysCharW X l w hw (sB s)) ∧
      ∀ g : ↥(DecW D w), rm g = cpolW rb g * ∏ s, ch s g
def IsBlock (X : Prov D) (l : ℕ) [Fact l.Prime] (h : ℕ) (c : X.Lev l) (mt : Ideal (X.Hk l c))
    (sh : D.what₂.Tau → ShapeData) : Prop :=
  (∃ rm : ResRep D l, X.attached l h c mt rm) ∧
    ∀ rm : ResRep D l, X.attached l h c mt rm → BlockAt X l h sh rm
def BlockGAt (X : Prov D) (l : ℕ) [Fact l.Prime] (h : ℕ) (sh : D.what₂.Tau → ShapeData) (rm : ResRep D l) : Prop :=
  ∃ (rb : GE D →* GL (Fin D.R.r) (kb l)) (ch : Fin D.R.t → ResRep D l)
    (sB : Fin D.R.t → DV.EmbC D → ℤ),
    (∀ σ, Finset.univ.image (fun s => sB s σ) = blockE D h sh (epE (X.ep l) σ)) ∧
    (∀ s, ch s ∈ crysChar X l (sB s)) ∧
    rm = cpol rb * ∏ s, ch s
def IsBlockG (X : Prov D) (l : ℕ) [Fact l.Prime] (h : ℕ) (c : X.Lev l) (mt : Ideal (X.Hk l c))
    (sh : D.what₂.Tau → ShapeData) : Prop :=
  (∃ rm : ResRep D l, X.attached l h c mt rm) ∧
    ∀ rm : ResRep D l, X.attached l h c mt rm → BlockGAt X l h sh rm
def excSet (D : D7) : Finset ℕ := D.host.small ∪ {D.host.q, D.host.d, D.host.pde, D.host.pde'}
def ramSet (D : D7) : Finset ℕ := D.host.small ∪ {D.host.q, D.host.d}
def InBox (D : D7) (h : ℕ) (lam : D.what₂.Tau → DomWeight D.R.nV) : Prop :=
  ∀ τ i, 0 ≤ Uv (lam τ) i ∧ Uv (lam τ) i ≤ (h : ℤ)
def ArthurRepresentationUpDown (_D : D7) (_X : Prov _D) : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (N : ℕ) (lam : DomWeight N)
    (φ : delSq (Zl l) N lam →ₗ[Zl l] MvPolynomial (Fin N × Fin N) (Zl l)),
    (∀ x, φ x ∈ nablaSq (Zl l) N lam) →
    (∀ (g : GL (Fin N) (Zl l)) (x : delSq (Zl l) N lam) (hx : sqAct (Zl l) N lam g x ∈ delSq (Zl l) N lam),
      φ ⟨_, hx⟩ = sqAct (Zl l) N lam g (φ x)) →
    ∃ a : Zl l, ∀ x, φ x = a • (x : MvPolynomial (Fin N × Fin N) (Zl l))
def wt2 (n : ℕ) : DomWeight 2 where
  w := ![(n : ℤ), 0]
  anti := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
def ShareLowerBound (_D : D7) (_X : Prov _D) : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (N : ℕ) (lam : DomWeight N),
    ∃ φ : delSq (Zl l) N lam →ₗ[Zl l] MvPolynomial (Fin N × Fin N) (Zl l),
      (∀ x, φ x ∈ nablaSq (Zl l) N lam) ∧
      (∀ (g : GL (Fin N) (Zl l)) (x : delSq (Zl l) N lam)
        (hx : sqAct (Zl l) N lam g x ∈ delSq (Zl l) N lam),
        φ ⟨_, hx⟩ = sqAct (Zl l) N lam g (φ x)) ∧
      ∀ f ∈ nablaSq (Zl l) N lam,
        ((l : Zl l) ^ (∑ p ∈ posPairs N, ex l (wt2 (Uv lam p.1 - Uv lam p.2 - 1).toNat))) • f ∈
          LinearMap.range φ
def adm1 (D : D7) (X : Prov D) : Prop := ArthurRepresentationUpDown D X ∧ ShareLowerBound D X
def adm2 (_D : D7) (_X : Prov _D) : Prop :=
  ∀ l n : ℕ, l.Prime → ex l (wt2 n) = maxVal l n
def Kills {N : ℕ} (l : ℕ) (lam : DomWeight N) (J : ℕ) : Prop :=
  ∀ f ∈ nablaSq (Zl l) N lam, ((l : Zl l) ^ J) • f ∈ delSq (Zl l) N lam
def NablaDeltaExponentBound : Prop :=
  ∀ (N l : ℕ), l.Prime → ∀ (lam : DomWeight N) (w : ℕ), (∀ i j, Uv lam i - Uv lam j ≤ (w : ℤ)) →
    Kills l lam (N.choose 2 * Nat.log l w) ∧ (w < l → Kills l lam 0)
def ExactExponentBlockSplitting : Prop :=
  ∀ (N l : ℕ), l.Prime → ∀ (lam : DomWeight N) (a w : ℕ), (∀ i j, Uv lam i - Uv lam j ≤ (w : ℤ)) →
    Kills l lam (ex l (topRows lam a) + ex l (botRows lam a) + min a N * (N - a) * Nat.log l w)
def adm3 (_D : D7) (_X : Prov _D) : Prop := NablaDeltaExponentBound ∧ ExactExponentBlockSplitting
def ArchimedeanSignatureMatching (D : D7) (X : Prov D) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ∉ ramSet D → ∀ (h : ℕ) (c : X.Lev l), X.hyp l c →
    ∀ (mu : D.what₂.Tau → DomWeight D.R.nV) (mt : Ideal (X.Hk l c)) [mt.IsMaximal],
    (∃ y ∈ locSet mt.primeCompl (MN X l c mu), ∀ a : X.O l, a ≠ 0 → algebraMap (X.O l) (X.Hk l c) a • y ≠ 0) →
    ∃ r ∈ crysRep X l h (fun τ => Uv (mu τ)), X.attached l h c mt r
def smallSum {N : ℕ} (U : Fin N → ℤ) (n : ℕ) : ℤ :=
  ((Multiset.sort (Finset.univ.val.map U)).take n).sum
def adm5 (D : D7) (_X : Prov D) : Prop :=
  ∃ (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW),
    (∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL),
      Formalism.MainNotions.DeltaInvariantLattices.WachMainTheorem ((HW l).W K 1 LL hA.2.2) (Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hA.2.2)) ∧
    Formalism.MainNotions.DeltaInvariantLattices.ConclusionE D HW F
def FLat {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K LL : FinExt l}
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))) : Prop :=
  (∀ (T' T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)), Formalism.WeaklyAdmissibleFiltrations.IsCrys (P.PD K) T'.ρ → Formalism.WeaklyAdmissibleFiltrations.IsCrys (P.PD K) T.ρ →
    ∀ f : Formalism.WeaklyAdmissibleFiltrations.LatHom T'.L T.L, Function.Injective f.f → Function.Injective (W.map f)) ∧
  ∀ (T' T R : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)), Formalism.WeaklyAdmissibleFiltrations.IsCrys (P.PD K) T'.ρ → Formalism.WeaklyAdmissibleFiltrations.IsCrys (P.PD K) T.ρ →
    Formalism.WeaklyAdmissibleFiltrations.IsCrys (P.PD K) R.ρ →
    ∀ (f : Formalism.WeaklyAdmissibleFiltrations.LatHom T'.L T.L) (c : ↥(OL LL)), c ≠ 0 →
    ∀ q : T.V →ₗ[↥LL.1] R.V,
      (∀ t ∈ T.L.T, q t ∈ R.L.T) →
      (∀ p ∈ R.L.T, ∃ t ∈ T.L.T, ∃ p' ∈ R.L.T, p = q t + c • p') →
      (∀ t ∈ T.L.T, (∃ p' ∈ R.L.T, q t = c • p') ↔ ∃ t' ∈ T'.L.T, f.f t' = t) →
      (∀ (g : ↥(GK K)), ∀ t ∈ T.L.T, ∃ p' ∈ R.L.T, q (T.ρ g t) - R.ρ g (q t) = c • p') →
      ∃ Q : W.DD T →ₗ[W.EE] W.DD R,
        (∀ y, ∃ x y', y = Q x + c • y') ∧
        (∀ x, (∃ y', Q x = c • y') ↔ x ∈ LinearMap.range (W.map f)) ∧
        (∀ x, ∃ y', Q (W.φD T x) - W.φD R (Q x) = c • y') ∧
        ∀ γ x, ∃ y', Q (W.γD T γ x) - W.γD R γ (Q x) = c • y'
def adm6 (D : D7) (_X : Prov D) : Prop :=
  ∀ (HW : HWOf D.loc) (_F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL),
    FLat ((HW l).W K 1 LL hA.2.2)
def SemiS {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) : Prop :=
  ∀ U : Submodule k V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → ∃ U' : Submodule k V, (∀ g, ∀ v ∈ U', ρ g v ∈ U') ∧ IsCompl U U'
def adm7 (_D : D7) (_X : Prov _D) : Prop :=
  ∀ (k G V V' : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module k V'] [FiniteDimensional k V'] (ρ : Representation k G V) (ρ' : Representation k G V'),
    SemiS ρ → SemiS ρ' → (∀ g, (ρ g).charpoly = (ρ' g).charpoly) →
    ∃ e : V ≃ₗ[k] V', ∀ g v, e (ρ g v) = ρ' g (e v)
def admitted (D : D7) (X : Prov D) : Prop := adm3 D X ∧ ArchimedeanSignatureMatching D X ∧ adm5 D X ∧ adm6 D X ∧ adm7 D X
def ConclusionW (D : D7) (X : Prov D) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ∉ ramSet D →
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E l) (h : ℕ)
    (U' : DV.EmbC D → Fin D.R.nV → ℤ),
    (∀ σ, AtW X l w hw σ → ∀ i, 0 ≤ U' σ i ∧ U' σ i ≤ (h : ℤ)) →
    ∀ r ∈ crysRepW X l w hw U', ∀ (rb : ↥(DecW D w) →* GL (Fin D.R.r) (kb l)) (ch : Fin D.R.t → ResRepW D l w)
      (sB : Fin D.R.t → DV.EmbC D → ℤ), (∀ s σ, AtW X l w hw σ → 0 ≤ sB s σ ∧ sB s σ ≤ (h : ℤ)) →
      (∀ s, ch s ∈ crysCharW X l w hw (sB s)) → (∀ g, r g = cpolW rb g * ∏ s, ch s g) →
    ∃ κ : Fin D.R.t → DV.EmbC D → ℤ,
      (∀ s σ, |κ s σ| * ((l : ℤ) - 1) ≤ (h : ℤ)) ∧
      (∀ σ, AtW X l w hw σ → (Finset.univ.val.map fun s => (sB s σ - κ s σ) % (l : ℤ)) ≤
              (Finset.univ.val.map fun i => U' σ i % (l : ℤ))) ∧
      (∀ σ, AtW X l w hw σ → smallSum (U' σ) D.R.t ≤
        ∑ s, (sB s σ + (l : ℤ) * κ s (prevE D l σ) - κ s σ))
def LogarithmicExponentBound (D : D7) : Prop :=
  ∀ l : ℕ, l.Prime → ∀ (lam : DomWeight D.R.nV) (w : ℕ), (∀ i j, Uv lam i - Uv lam j ≤ (w : ℤ)) →
    ex l lam ≤ D.R.nV.choose 2 * Nat.log l w ∧ (w < l → ex l lam = 0)
def ExponentBlockSplitting (D : D7) : Prop :=
  ∀ l : ℕ, l.Prime → ∀ (h : ℕ) (lam : DomWeight D.R.nV) (xm xp : ℤ),
    (∀ i, 0 ≤ Uv lam i ∧ Uv lam i ≤ (h : ℤ)) →
    (∀ i : Fin D.R.nV, (i : ℕ) < kCl D → xm ≤ Uv lam i ∧ Uv lam i ≤ xp) →
    ex l lam ≤ ex l (topRows lam (kCl D)) + ex l (botRows lam (kCl D)) +
      kCl D * (D.R.nV - kCl D) * Nat.log l h ∧
    ex l (topRows lam (kCl D)) ≤ (kCl D).choose 2 * Nat.log l (xp - xm).toNat ∧
    ((xp - xm).toNat < l → ex l (topRows lam (kCl D)) = 0) ∧
    (∀ w : ℤ, RowsWidth (Uv lam) (kCl D) w →
      ex l (botRows lam (kCl D)) ≤ (D.R.nV - kCl D).choose 2 * Nat.log l w.toNat ∧
        (w.toNat < l → ex l (botRows lam (kCl D)) = 0)) ∧
    (ex l (topRows lam (kCl D)) : ℝ) ≤ (kCl D : ℝ) ^ 2 * (Nat.log l ((xp - xm).toNat + kCl D) : ℝ) ∧
    ((xp - xm).toNat + kCl D < l → ex l (topRows lam (kCl D)) = 0) ∧
    (∀ w : ℤ, RowsWidth (Uv lam) (kCl D) w → w + (D.R.nV : ℤ) < (l : ℤ) →
        ex l (botRows lam (kCl D)) = 0) ∧
    (ex l (botRows lam (kCl D)) : ℝ) ≤
        ((D.R.nV : ℝ) - (kCl D : ℝ)) ^ 2 * Real.logb (l : ℝ) (2 * (h : ℝ) + (D.R.nV : ℝ))
def Conclusion1 (D : D7) (L : SizeData₂ D) (X : Prov D) : Prop :=
  (∀ l ∈ excSet D, l.Prime → ∀ (lam : D.what₂.Tau → DomWeight D.R.nV),
    (∀ (c : X.Lev l) (mt : Ideal (X.Hk l c)) [mt.IsMaximal], Incl X l c lam mt (JA D l lam)) ∧
    (∀ h : ℕ, InBox D h lam → (h : ℝ) ≤ 2 * L.sc.b → (D.R.nV : ℝ) ≤ L.sc.b → 3 ≤ L.sc.b →
      (JA D l lam : ℝ) * Real.log l ≤ (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * L.sc.L)) ∧
  (∀ (i : Fin 2) (h : ℕ) (lam : D.what₂.Tau → DomWeight D.R.nV),
    InBox D h lam → (h : ℝ) ≤ 2 * L.sc.b → ((D.R.k : ℝ) * L.sc.b) ^ 8 ≤ (D.host.g i : ℝ) →
    (D.R.nV : ℝ) ≤ L.sc.b → 3 ≤ L.sc.b →
    ∀ (c : X.Lev (D.host.g i)) (mt : Ideal (X.Hk (D.host.g i) c)) [mt.IsMaximal],
      Incl X (D.host.g i) c lam mt 0) ∧
  (∀ l : ℕ, l.Prime → l ∉ excSet D →
    ∀ (lam : D.what₂.Tau → DomWeight D.R.nV) (c : X.Lev l) (mt : Ideal (X.Hk l c)) [mt.IsMaximal],
      Incl X l c lam mt (JA D l lam)) ∧
  LogarithmicExponentBound D ∧ ExponentBlockSplitting D
def depth (D : D7) (h l : ℕ) (lam : D.what₂.Tau → DomWeight D.R.nV) (sh : D.what₂.Tau → ShapeData)
    (τ : D.what₂.Tau) : ℝ :=
  ((sh τ).q : ℝ) * (h : ℝ) +
    ((l : ℝ) * (mwF D D.R.t h l (fun τ => Uv (lam τ)) sh τ : ℝ) +
      (mw D D.R.t h l (fun τ => Uv (lam τ)) sh τ : ℝ)) * ((D.R.t : ℝ) + 2 * (kap h l : ℝ))
def cW (D : D7) (h l : ℕ) (lam : D.what₂.Tau → DomWeight D.R.nV) (sh : D.what₂.Tau → ShapeData)
    (τ : D.what₂.Tau) : ℝ :=
  (((sh τ).q : ℝ) + 2 * ((sh τ).j : ℝ)) * (((h : ℝ) + (D.R.nV : ℝ)) / ((l : ℝ) - 1) + 6) +
    (ex l (topRows (lam τ) (kCl D)) : ℝ) +
    (kCl D : ℝ) * ((((sh τ).xp - (sh τ).xm : ℤ) : ℝ) / (l : ℝ) + Il (sh τ).xm (sh τ).xp (sh τ).maxB l) +
    (if ((d0 (sh τ).xm (sh τ).maxB l : ℕ) : ℤ) < (sh τ).xm - (sh τ).maxB then
        min (min (kCl D : ℝ) (D.R.t : ℝ)) (depth D h l lam sh τ / (d0 (sh τ).xm (sh τ).maxB l : ℝ))
      else 0) +
    depth D h l lam sh τ / (l : ℝ) * (1 + max 0 (Real.log ((h : ℝ) / (l : ℝ))))
def Conclusion2 (D : D7) (X : Prov D) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ∉ excSet D →
  ∀ (h : ℕ) (lam : D.what₂.Tau → DomWeight D.R.nV) (sh : D.what₂.Tau → ShapeData),
    InBox D h lam → (∀ τ, HasShape (kCl D) D.R.t D.R.m (Uv (lam τ)) (sh τ)) →
    (∀ τ, Tight (kCl D) (Uv (lam τ)) (sh τ)) →
    (h : ℝ) + (D.R.nV : ℝ) < (l : ℝ) ^ 2 → D.R.nV + 1 < l → D.R.t + 2 * kap h l < l →
    ∀ (c : X.Lev l), X.hyp l c → ∀ (mt : Ideal (X.Hk l c)) [mt.IsMaximal], IsBlock X l h c mt sh →
      ∃ J : ℕ, (J : ℝ) ≤ ∑ τ, min (ex l (lam τ) : ℝ) (cW D h l lam sh τ) ∧ Incl X l c lam mt J
def primesUpTo (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime
def lJ (D : D7) (L : SizeData₂ D) (h : ℕ) : ℝ :=
  (D.R.m : ℝ) * L.sc.b * L.sc.x ^ L.sc.eps /
    ((D.R.k : ℝ) * ((D.R.m : ℝ) + (D.R.t : ℝ)) * Real.log (3 * (h : ℝ)))
def S2 (D : D7) (L : SizeData₂ D) (A0 : ℝ) (h : ℕ) (eta S h0 lStar : ℝ)
    (lam : D.what₂.Tau → DomWeight D.R.nV) (sh : D.what₂.Tau → ShapeData) : Prop :=
  InBox D h lam ∧
  L.sc.b ≤ (h : ℝ) ∧ (h : ℝ) ≤ 2 * L.sc.b ∧
  (D.R.t : ℝ) ≤ eta ∧ Real.log eta ≤ L.sc.x ^ (L.sc.eps / 4) ∧
  (∃ g : ℝ, 1 ≤ g ∧ S = (D.R.k : ℝ) * g ∧ Real.log g ≤ L.sc.x ^ (L.sc.eps / 4)) ∧
  (D.R.nV : ℝ) ≤ L.sc.x ^ A0 ∧ (D.R.t : ℝ) ≤ L.sc.x ^ A0 ∧ (D.R.f : ℝ) ≤ L.sc.x ^ A0 ∧
  (∀ i : Fin 2, ((D.R.k : ℝ) * L.sc.b) ^ 8 ≤ (D.host.g i : ℝ)) ∧
  (∀ τ, HasShape (kCl D) D.R.t D.R.m (Uv (lam τ)) (sh τ)) ∧
  (∀ τ, embG D τ ∈ D.host.thickPlaces →
    ((((sh τ).xp - (sh τ).xm : ℤ) : ℝ) ≤ S) ∧
    (∃ w : ℤ, RowsWidth (Uv (lam τ)) (kCl D) w ∧ (w : ℝ) ≤ 2 * eta) ∧
    ∀ i : Fin D.R.nV, (i : ℕ) < kCl D → ∀ x ∈ blockSet D.R.t (sh τ).maxB,
      L.sc.b - (D.R.t : ℝ) / 2 ≤ ((Uv (lam τ) i - x : ℤ) : ℝ) ∧
        ((Uv (lam τ) i - x : ℤ) : ℝ) ≤ L.sc.b + S + eta + 1 + (D.R.t : ℝ) / 2) ∧
  (∀ τ, embG D τ ∉ D.host.thickPlaces → Width (Uv (lam τ)) (L.sc.b' * L.sc.x ^ A0)) ∧
  0 < lStar ∧ 12 * L.sc.b / lStar + 2 * (D.R.t : ℝ) + 8 ≤ h0 ∧ lStar < lJ D L h ∧
  2 * eta + (D.R.t : ℝ) + 8 * L.sc.b / lStar + 7 < lStar ∧
  (∀ τ (i : Fin D.R.nV), IsLow (kCl D) D.R.t (sh τ) i → ∀ x ∈ blockSet D.R.t (sh τ).maxB,
    h0 / 2 - 1 - (D.R.t : ℝ) / 2 ≤ |((Uv (lam τ) i - x : ℤ) : ℝ)| ∧
      |((Uv (lam τ) i - x : ℤ) : ℝ)| ≤ eta + (D.R.t : ℝ) / 2) ∧
  (∀ τ, embG D τ ∉ D.host.thickPlaces → ∀ i : Fin D.R.nV, (i : ℕ) < kCl D →
    ∀ x ∈ blockSet D.R.t (sh τ).maxB, L.sc.w'' D.R.n / 2 ≤ |((Uv (lam τ) i - x : ℤ) : ℝ)|)
def Saturated (X : Prov D) (l : ℕ) (c : X.Lev l) (lam : D.what₂.Tau → DomWeight D.R.nV)
    (Z : Submodule (X.Hk l c) (Frm X l c lam)) : Prop :=
  ∀ (a : X.O l) (f : Frm X l c lam), a ≠ 0 → algebraMap (X.O l) (X.Hk l c) a • f ∈ Z → f ∈ Z
def CorIdeal (L : SizeData₂ D) (X : Prov D) (l : ℕ) [Fact l.Prime] (h : ℕ) (c : X.Lev l) (mt : Ideal (X.Hk l c))
    (sh : D.what₂.Tau → ShapeData) : Prop :=
  l ∈ excSet D ∨ (∃ i : Fin 2, l = D.host.g i) ∨ (l : ℝ) ≤ lJ D L h ∨ h + D.R.nV < l ∨
    (X.hyp l c ∧ IsBlock X l h c mt sh)
def CorIncl {D : D7} (L : SizeData₂ D) (X : Prov D) (h : ℕ) (lam : D.what₂.Tau → DomWeight D.R.nV)
    (sh : D.what₂.Tau → ShapeData) (J : ℕ → ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (c : X.Lev l) (mt : Ideal (X.Hk l c)) [mt.IsMaximal],
    CorIdeal L X l h c mt sh → Incl X l c lam mt (J l)
def CorIndex {D : D7} (L : SizeData₂ D) (X : Prov D) (h : ℕ) (lam : D.what₂.Tau → DomWeight D.R.nV)
    (sh : D.what₂.Tau → ShapeData) (J : ℕ → ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (c : X.Lev l) (Z : Submodule (X.Hk l c) (Frm X l c lam)),
    Saturated X l c lam Z →
    (∀ (mt : Ideal (X.Hk l c)) [mt.IsMaximal],
      (∃ z ∈ Z, (LocalizedModule.mk z 1 : LocalizedModule mt.primeCompl _) ≠ 0) →
        CorIdeal L X l h c mt sh) →
    ∀ (mt : Ideal (X.Hk l c)) [mt.IsMaximal],
      (∀ y ∈ locSet mt.primeCompl ((Z : Set _) ∩ MN X l c lam),
        (algebraMap (X.O l) (X.Hk l c) (((l : ℕ) : X.O l) ^ J l)) • y ∈
          locSet mt.primeCompl ((Z : Set _) ∩ MD X l c lam)) ∧
      idxZ X l c lam mt Z ≠ 0 ∧
      idxZ X l c lam mt Z ≤
        Nat.card (X.O l ⧸ Ideal.span {((l : ℕ) : X.O l) ^ J l}) ^ rankZ X l c lam Z
def PointsLemma (D : D7) (L : SizeData₂ D) (X : Prov D) (A0 C C2 : ℝ) : Prop :=
  ∀ (h : ℕ) (eta S h0 lStar : ℝ) (lam : D.what₂.Tau → DomWeight D.R.nV) (sh : D.what₂.Tau → ShapeData),
    S2 D L A0 h eta S h0 lStar lam sh →
    ∃ J : ℕ → ℕ,
      (∀ n : ℕ, ∑ l ∈ primesUpTo n, (J l : ℝ) * Real.log l ≤
        C * (D.host.T2.card : ℝ) * (D.R.m : ℝ) * L.sc.b * L.sc.x ^ (2 * L.sc.eps) +
          C2 * (D.R.m : ℝ) * L.sc.b) ∧
      CorIncl L X h lam sh J ∧ CorIndex L X h lam sh J
def Stmt (D : D7) (L : SizeData₂ D) (X : Prov D) (A0 C C2 : ℝ) : Prop :=
  admitted D X → ConclusionW D X ∧ Conclusion1 D L X ∧ Conclusion2 D X ∧ PointsLemma D L X A0 C C2
abbrev ProvF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), Prov (Fm.D x i)
def Conclusion1Family {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm) : Prop :=
  ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), Conclusion1 (Fm.D x i) (Fm.L x i) (XF x hx i)
def WeightModularityFamily {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm) : Prop :=
  ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), ConclusionW (Fm.D x i) (XF x hx i)
def Conclusion2Family {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm) : Prop :=
  ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), Conclusion2 (Fm.D x i) (XF x hx i)
def a0Of (l : List ℝ) : ℝ := max (l.getD 0 0 + 1) 6
def Conclusion3Family {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm) : Prop :=
  ∀ A0 : ℝ, ∃ x0 : ℝ,
    ∀ x : ℝ, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), PointsLemma (Fm.D x i) (Fm.L x i) (XF x hx i) A0 30 2
def AdmF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm) : Prop :=
  ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), admitted (Fm.D x i) (XF x hx i)
def LiteratureHypotheses (D : D7) (X : Prov D) : Prop := adm3 D X ∧ ArchimedeanSignatureMatching D X ∧ adm6 D X ∧ adm7 D X
def KudlaFamilyStatement {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm) : Prop :=
  AdmF Fm XF → WeightModularityFamily Fm XF ∧ Conclusion1Family Fm XF ∧ Conclusion2Family Fm XF ∧ Conclusion3Family Fm XF
end Formalism.MainNotions.JumpSetsAlt
end


