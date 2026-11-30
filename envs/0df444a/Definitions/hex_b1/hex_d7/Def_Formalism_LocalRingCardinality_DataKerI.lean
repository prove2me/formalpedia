-- Prove2me | Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
-- name    : Formalism_LocalRingCardinality_DataKerI
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:32:10.365048+00:00
-- url     : https://prove2.me/theorems/b1d74058-9f8b-4bd5-aded-7af574e5d60a
-- title:
--   Data Ker I
-- statement:
--   Definitions and structural lemmas for Data Ker I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKerI.lean

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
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
open Formalism.MainNotions.G NumberField
noncomputable section
namespace Formalism.BasicNotions
instance factResChar (D : D7) (w : D.what₂.places.Pl) : Fact (D.what₂.places.resChar w).Prime :=
  ⟨D.what₂.places.resChar_prime w⟩
namespace KM
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 : ℕ)
abbrev XZ (Lt : Type) (N0 N1 : ℕ) : Type := (Lt × ℕ × Fin N0) ⊕ (Lt × Fin N0 × Fin N1)
def minorXZ (s : Lt) (p : ℕ) (I : Fin p ↪o Fin N1) : MvPolynomial (XZ Lt N0 N1) ℤ :=
  Matrix.det (Matrix.of fun i k : Fin p => ∑ a : Fin N0,
    MvPolynomial.X (Sum.inl (s, (i : ℕ), a)) * MvPolynomial.X (Sum.inr (s, a, I k)))
def ColChoice (nu : Lt → YoungDiagram) : Type :=
  ∀ (s : Lt) (c : Fin ((nu s).rowLen 0)), Fin ((nu s).colLen c) ↪o Fin N1
def Gxz (nu : Lt → YoungDiagram) (I : ColChoice N1 nu) : MvPolynomial (XZ Lt N0 N1) ℤ :=
  ∏ s, ∏ c : Fin ((nu s).rowLen 0), minorXZ N0 N1 s ((nu s).colLen c) (I s c)
def applyAt0 (l : ℕ) [Fact l.Prime] (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l])
    (P : MvPolynomial (XZ Lt N0 N1) ℤ) : MvPolynomial (Lt × ℕ × Fin N0) ℂ_[l] :=
  ∑ μ ∈ P.support, MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp μ).1
    (((MvPolynomial.coeff μ P : ℤ) : ℂ_[l]) *
      ((Finsupp.sumFinsuppEquivProdFinsupp μ).2.prod fun _ n => (n.factorial : ℂ_[l])) *
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp μ).2 Th)
def nablaX (nu : Lt → YoungDiagram) (J : ColChoice N0 nu) : MvPolynomial (Lt × ℕ × Fin N0) ℤ :=
  ∏ s, ∏ c : Fin ((nu s).rowLen 0), Matrix.det (Matrix.of fun i k : Fin ((nu s).colLen c) =>
    (MvPolynomial.X (s, (i : ℕ), J s c k) : MvPolynomial (Lt × ℕ × Fin N0) ℤ))
end KM
def nuD (D : D7) (u : D.what₂.Word) (i : ℕ) (z : Bool × HH D) : YoungDiagram where
  cells := ((Finset.range (D.R.N i)) ×ˢ (Finset.range ⌈DV.nuRow D u (i + 1) (tauPl D z) 0⌉₊)).filter
    fun x => ∀ r' ≤ x.1, (x.2 : ℝ) < DV.nuRow D u (i + 1) (tauPl D z) r'
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    have hb1 : b.1 ≤ a.1 := hba.1
    have hb2 : b.2 ≤ a.2 := hba.2
    refine ⟨⟨lt_of_le_of_lt hb1 h1, lt_of_le_of_lt hb2 h2⟩, fun r' hr' => ?_⟩
    exact lt_of_le_of_lt (by exact_mod_cast hb2) (h3 r' (le_trans hr' hb1))
def NuRowOK (D : D7) : Prop :=
  ∀ u i, i < D.R.m → ∀ z r, (((nuD D u i z).rowLen r : ℕ) : ℝ) =
    if r < D.R.N i then DV.nuRow D u (i + 1) (tauPl D z) r else 0
def LevFree {D : D7} (Dx : DivX D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) : Prop :=
  D.what₂.places.resChar w ≠ (D.mem u).A.T ∧ D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) ∧
    D.what₂.places.resChar w ∉ Dx.Qp μ
open Classical in

def lamV {p : ℕ} [Fact p.Prime] (lam : (algebraicClosure ℚ ℂ) →+* ℂ_[p]) (x : ℂ) : ℂ_[p] :=
  if h : x ∈ algebraicClosure ℚ ℂ then lam ⟨x, h⟩ else 0
structure KerEnt (D : D7) (Dx : DivX D) (Tw : TwForms D) where

  lam : ∀ w : D.what₂.places.Pl, (algebraicClosure ℚ ℂ) →+* ℂ_[D.what₂.places.resChar w]
  iL : ∀ w : D.what₂.places.Pl, D.what₂.LL →+* ℂ_[D.what₂.places.resChar w]
  iL_lam : ∀ w x, iL w x = lamV (lam w) (D.what₂.embLL x)
  iL_int : ∀ w x, x ∈ intW D.what₂.places w ↔ ‖iL w x‖ ≤ 1

  Th : ∀ u μ (w : D.what₂.places.Pl) (i : ℕ), (D.chTw u μ).cls i → (D.chTw u μ).cls (i + 1) →
    MvPowerSeries ((Bool × HH D) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[D.what₂.places.resChar w]

  VQ : ∀ u μ (i : ℕ), (D.chTw u μ).cls i → Type
  [vqAcg : ∀ u μ i c, AddCommGroup (VQ u μ i c)]
  [vqMod : ∀ u μ i c, Module D.what₂.LL (VQ u μ i c)]
  ev : ∀ u μ i c, VQ u μ i c →ₛₗ[D.what₂.embLL] ((D.chTw u μ).Y i → ℂ)
  ev_inj : ∀ u μ i c, Function.Injective (ev u μ i c)

  prS : ∀ u μ (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i), VQ u μ i c →ₛₗ[iL w]
    Module.Dual ℂ_[D.what₂.places.resChar w]
      (MvPolynomial ((Bool × HH D) × ℕ × Fin (D.R.N i)) ℂ_[D.what₂.places.resChar w])

  prT : ∀ u μ (w : D.what₂.places.Pl) (i : ℕ) (c' : (D.chTw u μ).cls (i + 1)), VQ u μ (i + 1) c' →ₛₗ[iL w]
    (KM.ColChoice (D.R.N (i + 1)) (nuD D u i) → ℂ_[D.what₂.places.resChar w])

  prT_val : ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m → ∀ c' (v' : VQ u μ (i + 1) c') I,
    ∃ b : D.what₂.LL, ‖prT u μ w i c' v' I‖ = ‖iL w b‖

  lat_S : ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m → ∀ φ : (D.chTw u μ).cls i → (D.chTw u μ).Y i → ℂ,
    (∃ x ∈ locW D.what₂.places w ((Tw.fm u μ).lat i).L, (Tw.fm u μ).emb i x = φ) ↔
      (φ ∈ (Tw.fm u μ).Fi i ∧ ∀ c, ∃ v : VQ u μ i c, ev u μ i c v = φ c ∧
        ∀ J : KM.ColChoice (D.R.N i) (nuD D u i),
          ‖prS u μ w i c v (MvPolynomial.map (Int.castRingHom _) (KM.nablaX (D.R.N i) (nuD D u i) J))‖ ≤ 1)

  levelFree_lattice_condition : ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m →
    ∀ φ : (D.chTw u μ).cls (i + 1) → (D.chTw u μ).Y (i + 1) → ℂ,
    (∃ y ∈ locW D.what₂.places w ((Tw.fm u μ).lat (i + 1)).L, (Tw.fm u μ).emb (i + 1) y = φ) ↔
      (φ ∈ (Tw.fm u μ).Fi (i + 1) ∧ ∀ c', ∃ v' : VQ u μ (i + 1) c', ev u μ (i + 1) c' v' = φ c' ∧
        ∀ I, ‖prT u μ w i c' v' I‖ ≤ 1)

  un : ∀ u μ (w : D.what₂.places.Pl) (i : ℕ), (D.chTw u μ).cls i → (D.chTw u μ).cls (i + 1) → ℂ_[D.what₂.places.resChar w]
  un_ne : ∀ u μ w i c c', un u μ w i c c' ≠ 0

  kform : ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m → ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1))
    (v : VQ u μ i c) (v' : VQ u μ (i + 1) c'),
    ev u μ (i + 1) c' v' = (D.chTw u μ).Kmap i c c' (ev u μ i c v) →
    ∀ I, prT u μ w i c' v' I =
      un u μ w i c c' *
        prS u μ w i c v (KM.applyAt0 (D.R.N i) (D.R.N (i + 1)) (D.what₂.places.resChar w) (Th u μ w i c c')
          (KM.Gxz (D.R.N i) (D.R.N (i + 1)) (nuD D u i) I))
attribute [instance] KerEnt.vqAcg KerEnt.vqMod
namespace KerEnt
variable {D : D7} {Dx : DivX D} {Tw : TwForms D} (E : KerEnt D Dx Tw)
def UnUnit : Prop :=
  ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m → ∀ c c', ‖E.un u μ w i c c'‖ = 1
def valS (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c : (D.chTw u μ).cls i) :
    Set ((D.chTw u μ).Y i → ℂ) :=
  E.ev u μ i c '' {v | ∀ J : KM.ColChoice (D.R.N i) (nuD D u i),
    ‖E.prS u μ w i c v (MvPolynomial.map (Int.castRingHom _) (KM.nablaX (D.R.N i) (nuD D u i) J))‖ ≤ 1}
def valT (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (c' : (D.chTw u μ).cls (i + 1)) :
    Set ((D.chTw u μ).Y (i + 1) → ℂ) :=
  E.ev u μ (i + 1) c' '' {v' | ∀ I, ‖E.prT u μ w i c' v' I‖ ≤ 1}
end KerEnt
def linAt {σ κ : Type*} [Fintype κ] {p : ℕ} [Fact p.Prime] (c : σ → κ → ℂ_[p]) (F : MvPowerSeries σ ℂ_[p]) :
    MvPowerSeries κ ℂ_[p] :=
  MvPowerSeries.subst (fun k : σ => ∑ x : κ, algebraMap ℂ_[p] (MvPowerSeries κ ℂ_[p]) (c k x) * MvPowerSeries.X x) F
def posJ {D : D7} (Gt : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (Fl : Fills (D.gat u w h)) :
    (j : ℕ) → ((Σ v : Fin (Fl.Pj j).nV, Fin ((Fl.Pj j).n' v)) ≃ D.what₂.Tau)
  | 0 => Gt.gat_pos u w h
  | _ + 1 => Gt.gat_pos u w h
def rhoMat {D : D7} {Gt : GatTies D} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
    {Ch : Chain Lv} (Kp : LocalToGlobal₂ D Gt c Tw u w h Ch) (j : ℕ) (τ : D.what₂.Tau)
    (g : ∀ v, Matrix (Fin ((Fl.Pj j).m + 1)) (Fin ((Fl.Pj j).m + 1)) ((Fl.Pj j).Qq v)) :
    Matrix (Fin ((Fl.Pj j).m + 1)) (Fin ((Fl.Pj j).m + 1)) ℂ_[D.what₂.places.resChar w] :=
  (g ((posJ Gt u w h Fl j).symm τ).1).map fun y =>
    Kp.iK ((Fl.Pj j).ι ((posJ Gt u w h Fl j).symm τ).1
      ((((Fl.Pj j).σ ((posJ Gt u w h Fl j).symm τ).1) ^ ((posJ Gt u w h Fl j).symm τ).2.val) y))
open Classical in

def ThAtServed {D : D7} {Dx : DivX D} {Gt : GatTies D} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word}
    {w : D.what₂.places.Pl} {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)}
    {Lv : Levels Fl} {Ch : Chain Lv} (Kp : LocalToGlobal₂ D Gt c Tw u w h Ch) (E : KerEnt D Dx Tw) : Prop :=
  Kp.lam = E.lam w ∧
  ∃ g : ∀ (j : ℕ) (_ : Lv.comp j × (Fl.Pj j).Tup) (v : Fin (Fl.Pj j).nV),
      Matrix (Fin ((Fl.Pj j).m + 1)) (Fin ((Fl.Pj j).m + 1)) ((Fl.Pj j).Qq v),
    (∀ j, j ≤ D.R.m → ∀ La : Lv.comp j × (Fl.Pj j).Tup, (Fl.Pj j).IsLatTup La.2 →
      ∀ v, IsUnit (g j La v).det ∧ La.2 v = colSpan ((Fl.Pj j).W v) (g j La v)) ∧
    ∀ j, j < D.R.m → ∀ (hN : (Fl.Pj j).m + 1 = D.R.N j) (hN' : (Fl.Pj (j + 1)).m + 1 = D.R.N (j + 1))
      (La : Lv.comp j × (Fl.Pj j).Tup) (La' : Lv.comp (j + 1) × (Fl.Pj (j + 1)).Tup),
      (Fl.Pj j).IsLatTup La.2 → (Fl.Pj (j + 1)).IsLatTup La'.2 →
      ∃ c0 : D.what₂.Tau → ℂ_[D.what₂.places.resChar w], (∀ τ, ‖c0 τ‖ = 1) ∧
        E.Th u (D.what₂.muAt w) w j (Kp.cls j La.1 La.2) (Kp.cls (j + 1) La'.1 La'.2) =
          linAt (fun (k : D.what₂.Tau × Fin ((Fl.Pj (j + 1)).m + 1) × Fin ((Fl.Pj j).m + 1))
              (x : (Bool × HH D) × Fin (D.R.N j) × Fin (D.R.N (j + 1))) =>
            if tauPl D x.1 = k.1 then
              (if IsTypeV ((posJ Gt u w h Fl j).symm k.1).2 then
                c0 k.1 * (rhoMat Kp (j + 1) k.1 (g (j + 1) La')) k.2.1 (Fin.cast hN'.symm x.2.2) *
                  ((rhoMat Kp j k.1 (g j La))⁻¹) (Fin.cast hN.symm x.2.1) k.2.2
              else
                c0 k.1 * (((rhoMat Kp (j + 1) k.1 (g (j + 1) La'))⁻¹).transpose) k.2.1 (Fin.cast hN'.symm x.2.2) *
                  ((rhoMat Kp j k.1 (g j La)).transpose) (Fin.cast hN.symm x.2.1) k.2.2)
            else 0) (Kp.Th j La La')
end Formalism.BasicNotions


