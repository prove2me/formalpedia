-- Prove2me | Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:05:17.917978+00:00
-- url     : https://prove2.me/theorems/25698cfd-6017-5840-9e0c-0b49e6bf9799
-- title:
--   Lattice Bounds Of Three Parts
-- statement:
--   Definitions and structural lemmas for Lattice Bounds Of Three Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
section Chain
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]
def PStep (lenO : ℕ∞) (m : ℕ) (c : ℝ) (A B : Submodule O FF) (isGen : Prop) : Prop :=
  B ≤ A ∧ ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module O Q) (ob : ↥A →ₗ[O] Q),
    (∀ x : ↥A, ob x = 0 ↔ (x : FF) ∈ B) ∧
    (isGen → ∃ s : Finset Q, s.card ≤ m ∧ Submodule.span O (↑s : Set Q) = ⊤) ∧
    (¬ isGen → ∃ L kO : ℕ, Module.length O Q ≤ (L : ℕ∞) ∧ lenO = kO ∧ (L : ℝ) ≤ c * kO)
def PChain (lenO : ℕ∞) (m : ℕ) (c : ℝ) (A B : Submodule O FF) (ng nl : ℕ) : Prop :=
  ∃ (k : ℕ) (Fl : ℕ → Submodule O FF) (gen : Finset ℕ),
    Fl 0 = A ∧ Fl k = B ∧ gen ⊆ Finset.range k ∧ gen.card ≤ ng ∧ k - gen.card ≤ nl ∧
    ∀ i < k, PStep lenO m c (Fl i) (Fl (i + 1)) (i ∈ gen)
end Chain
def evens (n d : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun c : ZMod n => (c.val + d) % 2 = 0
def aN (l H : ℕ) : ℕ := ⌈aR l H⌉₊
def cocyclesToWachVectorsExponent (l h η S : ℕ) : ℝ :=
  (2 * (aN l (h + η) : ℝ) + 2 * (η : ℝ) + (S : ℝ)) / ((l : ℝ) - 1) + lam l (h + η) +
    2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig l h η + 2
def EB (l h η S : ℕ) : ℝ :=
  (3 * (aN l (h + η) : ℝ) + (S : ℝ) + 2 * (η : ℝ)) / ((l : ℝ) - 1) + 3 * lam l (h + η)
def wachVectorSubmoduleChainExponent (l h η S : ℕ) : ℝ :=
  (h : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) + 2 * EB l h η S + 3 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η) +
    3 * (S : ℝ) + 3 + 2 * lam l (h + η)
def sigC (l h η : ℕ) : ℕ := ⌈(((Formalism.MainNotions.CrystallineLiftingInputs.Mpar l h : ℕ) : ℝ) + (η : ℝ)) / ((l : ℝ) - 1) + 1⌉₊
def lenC (r m l H S : ℕ) : ℝ := (r : ℝ) * (S : ℝ) + 2 * (m : ℝ) * cD l H
def EG (l h η S : ℕ) : ℝ :=
  (3 * (aN l (h + η) : ℝ) + (S : ℝ) + 2 * (η : ℝ)) / ((l : ℝ) - 1) + lam l (h + η)
def wachVectorLiftingExponent (l h η S : ℕ) : ℝ :=
  (h : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) + ((S : ℝ) + 1) / ((l : ℝ) - 1) + (S : ℝ) + EG l h η S +
    2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η) + 6 + lam l (h + η)
def B6 (l h η S : ℕ) : ℝ := (S : ℝ) + EG l h η S + Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η) + lam l (h + η)
section Steps
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def QPowSmulMemPullback (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : ZMod n) (η : ℕ) (x : W.DD T) :
    Prop :=
  Formalism.MainNotions.LiftingTheory.qp W ^ η • x ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1) 1 ∧ Formalism.MainNotions.CrystallineLiftingInputs.InI W T c x
def RhoCoc (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : ZMod n) (M η σ : ℕ)
    (w : W.DD T) (κ : G → T.V) : Prop :=
  Formalism.MainNotions.CrystallineLiftingInputs.InI W T c w ∧ ∃ (hκ : κ ∈ latticeCocycles T.L) (z : W.DD T) (x : ↥(W.wachCocyclesDelta T)),
    Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc W T c 1 M η σ w z ∧ (x : W.DD T × W.DD T).1 = z ∧
    Formalism.MainNotions.CrystallineLiftingInputs.InPN W T M (x : W.DD T × W.DD T).2 ∧
    W.clK T x = Submodule.Quotient.mk (⟨κ, hκ⟩ : ↥(latticeCocycles T.L))
def CocyclesToWachVectorsBound [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m →
    ∃ s : ℕ, (s : ℝ) ≤ cocyclesToWachVectorsExponent PD.p (hpar n b S) η S ∧
    ∀ (FF : Type) [AddCommGroup FF] [Module O FF] [Module.Free O FF] [Module.Finite O FF]
      (g : FF →ₗ[O] ↥(latticeFiniteCocycles PD T₂.L)),
      ∃ (F₂ : Submodule O FF) (w : ZMod n → ↥F₂ →ₗ[O] W.DD T₂),
        PChain (lenOl PD (O := O)) m (lenC (finrank LL T₂.V) m PD.p (hpar n b S + η) S) ⊤ F₂ n 0 ∧
        (m = 0 → F₂ = ⊤) ∧
        (∀ c ∈ evens n d, ∀ f : ↥F₂, QPowSmulMemPullback W T₂ c η (w c f)) ∧
        ∀ f : ↥F₂, ∃ κ : ZMod n → G → T₂.V,
          (∀ c ∈ evens n d, RhoCoc W T₂ c (Formalism.MainNotions.CrystallineLiftingInputs.Mpar PD.p (hpar n b S)) η
            (sigC PD.p (hpar n b S) η) (w c f) (κ c)) ∧
          (((PD.p : O) ^ s) • (g (f : FF) : G → T₂.V) - (∑ c ∈ evens n d, κ c) ∈ latticeCoboundaries T₂.L ∨
            ((PD.p : O) ^ s) • (g (f : FF) : G → T₂.V) + (∑ c ∈ evens n d, κ c) ∈ latticeCoboundaries T₂.L)
def WachVectorSubmoduleChainBound [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m →
    ∃ e : ℕ, (e : ℝ) ≤ wachVectorSubmoduleChainExponent PD.p (hpar n b S) η S ∧
    ∀ c ∈ evens n d, ∀ (FF : Type) [AddCommGroup FF] [Module O FF] [Module.Free O FF]
      [Module.Finite O FF] (Fs : Submodule O FF) (w : ↥Fs →ₗ[O] W.DD T₂),
      (∀ f : ↥Fs, QPowSmulMemPullback W T₂ c η (w f)) →
      (∃ (F' : Submodule O FF) (hF' : F' ≤ Fs),
        PChain (lenOl PD (O := O)) m (lenC (finrank LL T₂.V) m PD.p (hpar n b S + η) S) Fs F' 6 3 ∧
        ∀ (f : ↥F') (j : ℕ), ∃ u : W.DD T₁, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c u ∧
          Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ 1 (((PD.p : O) ^ (j + e)) • w (Submodule.inclusion hF' f) - W.map F u)) ∧
      (m = 0 → ∀ (f : ↥Fs) (j : ℕ), ∃ u : W.DD T₁, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c u ∧
          Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ 1 (((PD.p : O) ^ (j + e + 3 * S)) • w f - W.map F u))
def RhoLift [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → ∀ c ∈ evens n d,
    ∀ (w : W.DD T₂) (u : W.DD T₁) (κ : G → T₂.V) (k : ℕ),
      Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c u →
      RhoCoc W T₂ c (Formalism.MainNotions.CrystallineLiftingInputs.Mpar PD.p (hpar n b S)) η (sigC PD.p (hpar n b S) η) w κ →
      Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ 1 (((PD.p : O) ^ k) • w - W.map F u) →
      ((PD.p : O) ^ k) • κ ∈ F.ImF PD
section Closure
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
theorem dl_smul {i : ZMod n} {x : W.DD T} (a : O) (h : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x) :
    Formalism.MainNotions.CrystallineLiftingInputs.DL W T i (a • x) :=
  ⟨by rw [smul_comm (letE i : LetA O n) a x, h.1], fun δ hδ => by rw [map_smul, h.2 δ hδ]⟩
theorem dl_add {i : ZMod n} {x x' : W.DD T} (h : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x)
    (h' : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x') : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i (x + x') :=
  ⟨by rw [smul_add, h.1, h'.1], fun δ hδ => by rw [map_add, h.2 δ hδ, h'.2 δ hδ]⟩
end Closure
def Hyp6 (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : ZMod n) (x : W.DD T) : Prop :=
  x ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T c x
def WachVectorLiftingBound [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m →
    ∃ e₂ : ℕ, (e₂ : ℝ) ≤ wachVectorLiftingExponent PD.p (hpar n b S) η S ∧
    ∀ c ∈ evens n d, ∀ (FF : Type) [AddCommGroup FF] [Module O FF] [Module.Free O FF]
      [Module.Finite O FF] (Fs : Submodule O FF) (w : ↥Fs →ₗ[O] W.DD T₂),
      (∀ f : ↥Fs, QPowSmulMemPullback W T₂ c η (w f)) →
      (∃ (F' : Submodule O FF) (hF' : F' ≤ Fs) (y : ↥F' →ₗ[O] W.DD T₁),
        PChain (lenOl PD (O := O)) m (lenC (finrank LL T₂.V) m PD.p (hpar n b S + η) S) Fs F' 3 1 ∧
        ∀ f : ↥F', Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c (y f) ∧
          Hyp6 W T₂ c (((PD.p : O) ^ e₂) • w (Submodule.inclusion hF' f) - W.map F (y f))) ∧
      (m = 0 → ∃ y : ↥Fs →ₗ[O] W.DD T₁, ∀ f : ↥Fs, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c (y f) ∧
          Hyp6 W T₂ c (((PD.p : O) ^ (e₂ + S)) • w f - W.map F (y f)))
def LatticeBoundSix [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m →
    ∃ e₆ : ℕ, (e₆ : ℝ) ≤ B6 PD.p (hpar n b S) η S ∧
    ∀ c ∈ evens n d, ∀ (FF : Type) [AddCommGroup FF] [Module O FF] [Module.Free O FF]
      [Module.Finite O FF] (Fs : Submodule O FF) (w : ↥Fs →ₗ[O] W.DD T₂),
      (∀ f : ↥Fs, Hyp6 W T₂ c (w f)) →
      (∃ (F' : Submodule O FF) (hF' : F' ≤ Fs),
        PChain (lenOl PD (O := O)) m (lenC (finrank LL T₂.V) m PD.p (hpar n b S + η) S) Fs F' 3 2 ∧
        ∀ f : ↥F', ∃ x : W.DD T₁, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c x ∧
          Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ 1 (((PD.p : O) ^ e₆) • w (Submodule.inclusion hF' f) - W.map F x)) ∧
      (m = 0 → ∀ f : ↥Fs, ∃ x : W.DD T₁, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c x ∧
          Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ 1 (((PD.p : O) ^ (e₆ + 2 * S)) • w f - W.map F x))
def LemmaGs [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → ∀ i : ZMod n, (i.val + d) % 2 = 1 →
    ∃ E : ℕ, (E : ℝ) ≤ (3 * aR PD.p (hpar n b S + η) + S + 2 * η) / ((PD.p : ℝ) - 1) +
        lam PD.p (hpar n b S + η) ∧
      ∀ x ∈ (fun z => φVB PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) z)) ''
          Formalism.MainNotions.CrystallineLiftingInputs.Dlat W T₂ (i - 2),
        x ∈ FilCris PD T₂.ρ (b i : ℤ) →
        ((PD.p : LL) ^ (⌈(E : ℝ) + Formalism.MainNotions.CrystallineLiftingInputs.sig2 PD.p (hpar n b S + η) +
          ((b (i - 1) + S : ℕ) : ℝ) - (b i : ℝ)⌉ : ℤ)) • x ∈ Formalism.MainNotions.CrystallineLiftingInputs.DlatImg W F i
def NDl (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) : Submodule O (W.DD T) where
  carrier := {x | x ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x}
  zero_mem' := ⟨(W.N T).zero_mem, by simp [Formalism.MainNotions.CrystallineLiftingInputs.DL]⟩
  add_mem' := fun ha hb => ⟨(W.N T).add_mem ha.1 hb.1, dl_add W T ha.2 hb.2⟩
  smul_mem' := fun a x hx => ⟨by rw [← algebraMap_smul (LetA O n) a x]; exact (W.N T).smul_mem _ hx.1,
    dl_smul W T a hx.2⟩
def PhiPullΔ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) : Submodule O (W.DD T) :=
  Submodule.span O {y | ∃ a ∈ W.AΔ, ∃ x ∈ NDl W T (i - 1), y = a • W.φD T x}
def LemmaDN [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → ∀ i ∈ evens n d,
    ∃ s : Finset (W.DD T₂), s.card ≤ m ∧ (↑s : Set (W.DD T₂)) ⊆ NDl W T₂ i ∧
      ∃ L kO : ℕ, Module.length O (↥(NDl W T₂ i) ⧸
          ((NDl W T₂ i).map (W.π₀ • (LinearMap.id : W.DD T₂ →ₗ[O] W.DD T₂)) ⊔
            (PhiPullΔ W T₂ i).map
              ((Formalism.MainNotions.LiftingTheory.qp W ^ (b i + S)) • (LinearMap.id : W.DD T₂ →ₗ[O] W.DD T₂)) ⊔
            Submodule.span O (↑s : Set (W.DD T₂))).comap (NDl W T₂ i).subtype) ≤ (L : ℕ∞) ∧
        lenOl PD (O := O) = kO ∧
        (L : ℝ) ≤ lenC (finrank LL T₂.V) m PD.p (hpar n b S + η) S * kO
end Steps
def cocyclesToWachVectorsBoundAtGoodExtensions (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], CocyclesToWachVectorsBound ((HW l).W K 1 LL hg)
def wachVectorSubmoduleChainBoundAtGoodExtensions (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], WachVectorSubmoduleChainBound ((HW l).W K 1 LL hg)
def rhoLift (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], RhoLift ((HW l).W K 1 LL hg)
def wachVectorLiftingBoundAtGoodExtensions (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], WachVectorLiftingBound ((HW l).W K 1 LL hg)
def steps6 (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], LatticeBoundSix ((HW l).W K 1 LL hg)
end Formalism.MainNotions.RamifiedCoefficientChains.S9


