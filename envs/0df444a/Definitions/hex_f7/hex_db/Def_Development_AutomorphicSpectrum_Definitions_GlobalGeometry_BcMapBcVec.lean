-- Prove2me | Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:25:24.581446+00:00
-- url     : https://prove2.me/theorems/f7db3634-7799-5a10-9b81-6a482e89cbc7
-- title:
--   Bc Map Bc Vec
-- statement:
--   Definitions and structural lemmas for Bc Map Bc Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/BcMapBcVec.lean

import Mathlib
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_f5.hex_30.Def_Formalism_LocalToGlobal_Divisibility_Frames
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open Module NumberField IsDedekindDomain MeasureTheory
open scoped Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Rec.Lat
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section BC
variable {K L Rl : Type} [Field K] [Field L] [AddCommGroup Rl] [Module K Rl]
open Classical in

def basV (C : Submodule K Rl) (i : Fin (finrank K C)) : C :=
  if _h : Module.Finite K C then Module.finBasis K C i else 0
open Classical in

def crdV (C : Submodule K Rl) : C →ₗ[K] (Fin (finrank K C) → K) :=
  if _h : Module.Finite K C then (Module.finBasis K C).equivFun.toLinearMap else 0
open Classical in

def resL (C C' : Submodule K Rl) (f : Rl →ₗ[K] Rl) : C →ₗ[K] C' :=
  if h : ∀ x ∈ C, f x ∈ C' then f.restrict h else 0
def matV (C C' : Submodule K Rl) (f : Rl →ₗ[K] Rl) : Matrix (Fin (finrank K C')) (Fin (finrank K C)) K :=
  Matrix.of fun k i => crdV C' (resL C C' f (basV C i)) k
variable (φ : K →+* L)
def bcVec (C : Submodule K Rl) (x : C) : Fin (finrank K C) → L := fun i => φ (crdV C x i)
def bcMap (C C' : Submodule K Rl) (f : Rl →ₗ[K] Rl) : (Fin (finrank K C) → L) →ₗ[L] (Fin (finrank K C') → L) :=
  ((matV C C' f).map φ).mulVecLin
def bcLat (C : Submodule K Rl) (M : Set Rl) : Submodule (𝓞 L) (Fin (finrank K C) → L) :=
  Submodule.span (𝓞 L) (bcVec φ C '' {x : C | (x : Rl) ∈ M})
open Classical in

def preF (z : L) : K := if h : ∃ a, φ a = z then h.choose else 0
end BC
section OLat
variable {K Rl : Type} [Field K] [NumberField K] [CommRing Rl] [Algebra K Rl] [Algebra (𝓞 K) Rl] [IsScalarTower (𝓞 K) K Rl]
def supLat (C : Submodule K Rl) (Vs : HeightOneSpectrum (𝓞 K) → Set (Rl → EReal)) (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v) :
    Submodule (𝓞 K) Rl :=
  (latOf C Vs hV).map (C.subtype.restrictScalars (𝓞 K))
end OLat
section SecZ
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
variable (pts : ∀ (S : Type) [CommRing S] [Algebra K S], Type)
variable (mapR : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T],
  (S →ₐ[K] T) → pts S → pts T → Prop)
variable (borR : ∀ {S : Type} [CommRing S] [Algebra K S], (ι → Sˣ) → pts S → pts S → Prop)
def secWZ (e : ι → ℤ) : Submodule K (Rules pts) where
  carrier := {f | IsNatural pts mapR f ∧ ∀ (p : TRing K) (t : ι → (p.R)ˣ) (y y' : pts p.R), borR t y y' →
      f p y' = ((∏ i, t i ^ e i : (p.R)ˣ) : p.R) * f p y}
  zero_mem' := ⟨fun p q φ y z _ => by simp, fun p t y y' _ => by simp⟩
  add_mem' := fun {f g} hf hg =>
    ⟨fun p q φ y z h => by simp [hf.1 p q φ y z h, hg.1 p q φ y z h],
     fun p t y y' h => by simp [hf.2 p t y y' h, hg.2 p t y y' h, mul_add]⟩
  smul_mem' := fun c f hf =>
    ⟨fun p q φ y z h => by simp [hf.1 p q φ y z h],
     fun p t y y' h => by simp [hf.2 p t y y' h]⟩
end SecZ
section Forms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
abbrev ExZ (E : Type) [Field E] : Type := (E →+* ℂ) × ℕ → ℤ
def exZ (Dw : Datum H) (a : ExZ E) (n : ℕ) : Ix Dw → ℤ
  | none => n
  | some x => a (x.1, x.2)
variable (Xo : Moduli Dw l) (c : Coeff l)
def secZ (a : ExZ E) (n : ℕ) : Submodule c.F (Rul Xo c) :=
  secWZ (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (fun t y y' => FrBor t y y') (exZ Dw a n)
variable {Xo c} {r : ℕ}
open Classical in

def laZ {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (a : ExZ E) (n : ℕ) (k : U.Comp) : Wt (U.X k).Ψ r :=
  fun τ j => if (U.X k).p0 ≤ (j : ℕ) then
      a (Function.invFun (relab c σ) τ.1, (j : ℕ) - (U.X k).p0) + ((n / 2 : ℕ) : ℤ)
    else -a (Function.invFun (relab c σ) (conjEmb τ.1), (U.X k).p0 - 1 - (j : ℕ)) - ((n / 2 : ℕ) : ℤ)
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
def cuspZ (a : ExZ E) (n : ℕ) : Submodule c.F (Rul Xo c) :=
  secZ Xo c a n ⊓ ⨅ (σ : c.F →+* ℂ) (_ : GoodEmb c σ), (holSub (U σ).X (laZ (U σ) a n)).comap (rdU (U σ))
def latZ (a : ExZ E) (n : ℕ) : Submodule (𝓞 c.F) (Rul Xo c) :=
  supLat (cuspZ U a n) (valSet Xo c (algCls Xo c)) fun la => isVal_valSet la
def lieZ (Dw : Datum H) (x : ℝ) (a : ExZ E) : ℝ :=
  Real.exp (-((∑ τ : E →+* ℂ, ∑ i : Fin (Dw.mult τ), (a (τ, i) : ℝ)) / 2) * Real.log (2 * Real.pi * x))
def supZ (x : ℝ) (σ : c.F →+* ℂ) (a : ExZ E) (n : ℕ) (f : Rul Xo c) : ENNReal :=
  ENNReal.ofReal (lieZ Dw x a) * supE (U σ).X (laZ (U σ) a n) (rdU (U σ) f)
end Forms
section Pet
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (W : HSp D) (dict : ∀ σ : c.F →+* ℂ, GA D W → Σ k, Frame ((U σ).X k).Ψ D.R.r)
abbrev rk (a : ExZ D.host.E) (n : ℕ) : ℕ := finrank c.F (cuspZ U a n)
def ML {L : Type} [Field L] (φ : c.F →+* L) (a : ExZ D.host.E) (n : ℕ) : Submodule (𝓞 L) (Fin (rk U a n) → L) :=
  bcLat φ (cuspZ U a n) (latZ U a n : Set (Rul Xo c))
def fn (σ : c.F →+* ℂ) (f : Rul Xo c) (q : AutQ W) : ℂ :=
  rdU (U σ) f (dict σ q.out).1 (dict σ q.out).2
def petZ (σ : c.F →+* ℂ) (a : ExZ D.host.E) (f g : Rul Xo c) : ℂ :=
  ((lieZ Dw (xiR D) a ^ 2 : ℝ) : ℂ) * ∫ q, starRingEnd ℂ (fn U W dict σ f q) * fn U W dict σ g q ∂(muQ1 W)
def gramG (σ : c.F →+* ℂ) (a : ExZ D.host.E) (n : ℕ) : Matrix (Fin (rk U a n)) (Fin (rk U a n)) ℂ :=
  Matrix.of fun k k' => petZ U W dict σ a (basV (cuspZ U a n) k : Rul Xo c) (basV (cuspZ U a n) k' : Rul Xo c)
open Classical in

def gramZ (σ : c.F →+* ℂ) (a : ExZ D.host.E) (n : ℕ) : Matrix (Fin (rk U a n)) (Fin (rk U a n)) ℂ :=
  if GoodEmb c σ then gramG U W dict σ a n else (gramG U W dict ((starRingEnd ℂ).comp σ) a n)ᵀ
def XZ {L : Type} [Field L] (φ : c.F →+* L) (a : ExZ D.host.E) (n : ℕ) (v : InfinitePlace L) :
    Matrix (Fin (rk U a n)) (Fin (rk U a n)) ℂ :=
  frameOf (gramZ U W dict (v.embedding.comp φ) a n)
def MF (a : ExZ D.host.E) (n : ℕ) : Submodule (𝓞 c.F) (Fin (rk U a n) → c.F) :=
  bcLat (RingHom.id c.F) (cuspZ U a n) (latZ U a n : Set (Rul Xo c))
def XF (a : ExZ D.host.E) (n : ℕ) (v : InfinitePlace c.F) : Matrix (Fin (rk U a n)) (Fin (rk U a n)) ℂ :=
  frameOf (gramZ U W dict v.embedding a n)
end Pet
end GlobalTheory.CompanionTheory.Ar.Rec.Lat


