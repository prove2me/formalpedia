-- Prove2me | Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OfFirstStepLoc
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OfFirstStepLoc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T21:00:31.428191+00:00
-- url     : https://prove2.me/theorems/952d5787-698d-5957-8cbf-ab8da2e7429c
-- title:
--   Of First Step Loc
-- statement:
--   Definitions and structural lemmas for Of First Step Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/OfFirstStepLoc.lean

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2c.hex_d3.Thm_Formalism_IndefR_Links_RealDat3_characterisation_of_weak
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_Lnk_Mod_reads
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_6b.hex_fd.Thm_GlobalTheory_CuspGL_psi_eq
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4e.hex_16.Thm_GlobalTheory_Triple_IsTripleFor_triple
import Theorems.hex_7b.hex_dd.Thm_GlobalTheory_Triple_IsTripleWith_hEig_zero
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.SeriesTie NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
namespace GlobalTheory.TwInputs
def RealSide.ofPins {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
    {C : Formalism.L2.Pj.CoreJ D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat3 D A3 C.Q.c.F} {F : Face3 D A3}
    {cG : G0 R.Pg D.R.r ≃* G0g D.nd} (geo : GlobalTheory.RealGeo.GeoHalf C R.toRealDat fun _ => 1) (p : GlobalTheory.Mem.R3.Pins R F cG)
    (h : GlobalTheory.Mem.R3.Holds R F) (g : GlobalTheory.RealGeo.InGeo geo) (f : Finite T) (hh : HostHyp D) (s : ∀ j, FWT.VStd D j)
    (z : 8 * D.R.f * D.R.r + 4 ≤ D.R.nV) : RealSide D :=
  { Γ := G, Pl0 := Pl0, I0 := I0, T := T, A3 := A3, core := C, R := R, F := F, cG := cG, geo := geo,
    char := RealDat3.characterisation_of_weak p.char h.aux.ex, phs := p.phs, guard := p.keep.guard, valKs := p.keep.valKs,
    idem := by obtain ⟨_, _, _, h2, _⟩ := p.keep.grp; exact h2
    unif := h.prim.unif, integral := h.aux.integral, inGeo := g, finT := f, host := hh, std := s, size := z }
section Second
variable {D : D7} (X : RealSide D) (S : RatDat D.ntw) {cf : CharFrame D} {Rw : RowSide D} {low : Finset ℕ} {Pq} {hL} {eig} {θ}
  (Bs : SideB D cf Rw low Pq S hL eig θ) (fi : ∀ i : Fin D.R.m, FormsIso (S.A ((i : ℕ) + 1)) (X.R.FW i))
  (geq : ∀ (i : Fin D.R.m) (g : S.G), X.cG (X.R.eG ((fi i).eG g)) = S.eG g)
def formsOf : NExpRealS X.R X.cG S :=
  ⟨fi, geq, Bs.rho, Bs.chiL, Bs.eF, fun i j b h1 h2 => ⟨1, one_ne_zero,
    fun x hx => by rw [one_smul]; exact (Bs.bsup i j b h1 h2 x).1 hx,
    fun x hx => by rw [one_smul]; exact (Bs.bsup i j b h1 h2 x).2 hx⟩, Bs.act⟩
def heckeOf : NExpRealH X.R X.cG S (formsOf X S Bs fi geq) :=
  { hL := hL, hs := Bs.hs, cHk := fun i b k P => algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (Bs.cHk i b P) ^ k
    cHk_zero := fun _ _ _ => pow_zero _, cHk_unit := fun i b P => ((Bs.cHk i b P).isUnit.map _).pow _
    cHk_pow := fun _ _ _ _ => by rw [pow_one], hkEq := Bs.hkEq }
def SerSide.ofSecondStep (E : IntegralHeckeForms.XD D) (hr : GlobalTheory.ExportPin.Reads X.R X.cG S (formsOf X S Bs fi geq) hL)
    (Z : ExportTie (formsOf X S Bs fi geq) X.geo.v₀)
    (gt : GrpTie D X.A3.A X.F.P0 X.F.ψ0 X.F.P1 X.F.ψ1 (X.R.eG.trans X.cG))
    (no : ∀ i j, j ∉ Finset.Icc 1 D.R.m → ∀ b, Subsingleton (D.nexp.Fm i j b))
    (al : ∀ i, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b a, a ∈ E.Dat0 i j b)
    (lo : ∀ i (P : PlE D.host), ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK *
      (D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde') : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → P ∈ D.ntw.S0 i)
    (sb : ∀ i, ∀ P ∈ X.R.Sb, P ∈ D.ntw.S0 i) : SerSide X E :=
  { S := S, YS := formsOf X S Bs fi geq, sup := Bs.bsup, H := heckeOf X S Bs fi geq, reads := hr
    del := fun i b P hP σ hσ => by
      change algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (Bs.cHk i b P) ^ 1 = _
      rw [pow_one, Bs.cHk_del i b P hP σ hσ]; rfl
    Z := Z, U_eq := fun g => (gt.lvl0 g).symm
    psi_eq := fun i b g h => by
      obtain ⟨x, h1, h2⟩ := gt.psi0 g h i b
      rw [← map_inv₀, ← Units.val_inv_eq_inv_val, ← h1]
      exact (congrArg (Z.ρ.e i b) h2).trans (Z.good.e_LL0 i b x)
    low := lo, Sb := sb
    B_range := fun i _ j _ b => Bs.tw.B_range i j b
    hk_emb := fun i j b k P x h1 h2 h => Bs.hk_emb i j b k P x h1 h2 h.2.2.2 h.2.2.1 h.2.1
    hk_split := fun i _ j _ b k P h => by
      obtain ⟨s, hs⟩ := Bs.tw.hk_split i j b k P h.2.2.2
      rw [hs]; exact Polynomial.Splits.multisetProd (by
        intro p hp; obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hp; exact Polynomial.Splits.X_sub_C a)
    off := fun i _ => ⟨no i, Bs.hEig_zero i⟩
    all := al }
example : (heckeOf X S Bs fi geq).hL = hL := rfl
example (i : D.ntw.Tw) (b : Bool) (P : PlE D.host) : (heckeOf X S Bs fi geq).cHk i b 0 P = 1 := pow_zero _
end Second
def GalSide.ofFirstStep {D : D7} {cf : CharFrame D} {jE : D.host.E →+* Qb} (A : SideA D cf jE) (tr : GlobalTheory.Triple.IsTriple D)
    (lam : GlobalTheory.LamTie.LamDat D) (ok : lam.Ok) (tie : GlobalTheory.LamTie.IsLamTie D.ntw lam) (rank : 100 ≤ D.R.r)
    (primes : ∀ k, 2 * D.R.r ≤ D.host.g k) : GalSide D :=
  { wd := A.wdT, lab := A.lab, cf := cf, chr := A.chr, triple := tr, lam := lam, lamOk := ok, lamTie := tie, rank := rank,
    primes := primes }
def GalSide.ofFirstStepLoc {D : D7} {cf : CharFrame D} {jE : D.host.E →+* Qb} (A : SideA D cf jE) (L : LocAll (lay0 D))
    (chr : CharSide (withLoc L) (cfL L cf)) (tr : GlobalTheory.Triple.IsTriple (withLoc L)) (lam : GlobalTheory.LamTie.LamDat (withLoc L)) (ok : lam.Ok)
    (tie : GlobalTheory.LamTie.IsLamTie (withLoc L).ntw lam) (rank : 100 ≤ D.R.r) (primes : ∀ k, 2 * D.R.r ≤ D.host.g k) :
    GalSide (withLoc L) :=
  { wd := { A.wdT with }, lab := A.lab, cf := cfL L cf, chr := chr, triple := tr, lam := lam, lamOk := ok, lamTie := tie,
    rank := rank, primes := primes }
end GlobalTheory.TwInputs
end


