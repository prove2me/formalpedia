-- Prove2me | Definitions.hex_45.hex_35.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_DefsNN
-- name    : Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_DefsNN
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:33.489421+00:00
-- url     : https://prove2.me/theorems/4535a788-d663-42ff-b83d-be0161bf3448
-- title:
--   Defs NN
-- statement:
--   Definitions and structural lemmas for Defs NN, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/DefsNN.lean

import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_8b.hex_84.Def_Formalism_RealPlaceAnalysis_FockPairGl
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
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
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions MvPolynomial
namespace Formalism.L2.Geo.Def
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable instance ssFin (n : ℕ) (ν : Fin n → ℕ) : Fintype (Formalism.GradedWeylDivisibility.ssIdx n n ν) :=
  (Formalism.GradedWeylDivisibility.sSIdxFinite n n ν).fintype
def ssb (K : Type) [Field K] (n : ℕ) (ν : Fin n → ℕ) : Formalism.GradedWeylDivisibility.ssIdx n n ν → MvPolynomial (Fin n × Fin n) K :=
  (Formalism.GradedWeylDivisibility.sSBasis K n n ν).choose
def tenP {ι K : Type} [Fintype ι] [CommRing K] {n : ℕ} (f : ι → MvPolynomial (Fin n × Fin n) K) :
    MvPolynomial (ι × Fin n × Fin n) K :=
  ∏ τ, rename (Prod.mk τ) (f τ)
def nfD {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (p q : MvPolynomial (ι × Fin n × Fin n) ℂ) : ℂ :=
  Formalism.REAL.fockF p q / ∏ τ, Formalism.REAL.fockF (extremal ℂ n (lam τ)) (extremal ℂ n (lam τ))
variable (D : D7)
abbrev VarT : Type := D.what₂.Tau × Fin (nW D) × Fin (nW D)
def intLat (κ : D.what₂.Tau → DomWeight (nW D)) : Submodule (𝓞 D.what₂.LL) (MvPolynomial (VarT D) D.what₂.LL) :=
  Submodule.map (mapAlgHom (Algebra.ofId (𝓞 D.what₂.LL) D.what₂.LL)).toLinearMap
    (Formalism.GradedWeylDivisibility.tensorLat (𝓞 D.what₂.LL) (𝓞 D.what₂.LL) (fun τ => Formalism.GradedWeylDivisibility.dualWeyl (𝓞 D.what₂.LL) (nW D) (nW D) (κ τ).natW))
def twistB (B : D.what₂.Tau → GL (Fin (nW D)) D.what₂.LL) (e : D.what₂.Tau → ℤ) : D.what₂.LL :=
  ((∏ τ, (Matrix.GeneralLinearGroup.det (B τ)) ^ (e τ) : D.what₂.LLˣ) : D.what₂.LL)
def twAct (B : D.what₂.Tau → GL (Fin (nW D)) D.what₂.LL) (e : D.what₂.Tau → ℤ) :
    MvPolynomial (VarT D) D.what₂.LL →ₗ[𝓞 D.what₂.LL] MvPolynomial (VarT D) D.what₂.LL :=
  (twistB D B e • (Formalism.GradedWeylDivisibility.blockAct D.what₂.LL (fun τ => (B τ : Matrix (Fin (nW D)) (Fin (nW D)) D.what₂.LL))).toLinearMap).restrictScalars
    (𝓞 D.what₂.LL)
def LocEq (w : HeightOneSpectrum (𝓞 D.what₂.LL)) (A B : Submodule (𝓞 D.what₂.LL) (Fin (nW D) → D.what₂.LL)) : Prop :=
  Formalism.HermitianLatticesTheory.locS (@Ideal.primeCompl _ _ w.asIdeal w.isPrime) A = Formalism.HermitianLatticesTheory.locS (@Ideal.primeCompl _ _ w.asIdeal w.isPrime) B
def colSpan (B : GL (Fin (nW D)) D.what₂.LL) : Submodule (𝓞 D.what₂.LL) (Fin (nW D) → D.what₂.LL) :=
  Submodule.span (𝓞 D.what₂.LL) (Set.range fun t a => (B : Matrix (Fin (nW D)) (Fin (nW D)) D.what₂.LL) a t)
def FibLat (ell : D.what₂.Tau → HLat D.what₂.LL) (κ : D.what₂.Tau → DomWeight (nW D)) (c : XDef D) :
    Submodule (𝓞 D.what₂.LL) (MvPolynomial (VarT D) D.what₂.LL) :=
  ⨅ (w : HeightOneSpectrum (𝓞 D.what₂.LL)) (B : D.what₂.Tau → GL (Fin (nW D)) D.what₂.LL)
    (_ : ∀ τ, LocEq D w (TxLat D ell c τ) (colSpan D (B τ))),
    Submodule.comap (twAct D B (fun τ => (κ τ).detShift))
      (Formalism.HermitianLatticesTheory.locS (@Ideal.primeCompl _ _ w.asIdeal w.isPrime) (intLat D κ))
abbrev NNIdx (R : Finset (XDef D)) (κ : D.what₂.Tau → DomWeight (nW D)) : Type :=
  {c // c ∈ R} × (∀ τ, Formalism.GradedWeylDivisibility.ssIdx (nW D) (nW D) (κ τ).natW)
section NN
variable (ell : D.what₂.Tau → HLat D.what₂.LL) (κ : D.what₂.Tau → DomWeight (nW D)) (R : Finset (XDef D))
def bPoly (i : NNIdx D R κ) : MvPolynomial (VarT D) D.what₂.LL :=
  tenP (fun τ => ssb D.what₂.LL (nW D) (κ τ).natW (i.2 τ))
open Classical in

def polyAt (c : {c // c ∈ R}) : (NNIdx D R κ → D.what₂.LL) →ₗ[D.what₂.LL] MvPolynomial (VarT D) D.what₂.LL where
  toFun x := ∑ i : NNIdx D R κ, if i.1 = c then x i • bPoly D κ R i else 0
  map_add' x y := by simp only [Pi.add_apply, add_smul]; rw [← Finset.sum_add_distrib]; congr 1; funext i; split_ifs <;> simp
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]; congr 1; funext i; split_ifs <;> simp [mul_smul]
def NNLat : Submodule (𝓞 D.what₂.LL) (NNIdx D R κ → D.what₂.LL) :=
  ⨅ c : {c // c ∈ R}, Submodule.comap ((polyAt D κ R c).restrictScalars (𝓞 D.what₂.LL)) (FibLat D ell κ c.1)
def atFrame (v : InfinitePlace D.what₂.LL) (c : XDef D) (F : MvPolynomial (VarT D) D.what₂.LL) :
    MvPolynomial (VarT D) ℂ :=
  Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (Tx D ell c τ).X v) (MvPolynomial.map v.embedding F)
def twAbs (v : InfinitePlace D.what₂.LL) (c : XDef D) : ℝ :=
  ∏ τ, ‖((Tx D ell c τ).X v).det‖ ^ (2 * (κ τ).detShift)
open Classical in

def gramNN (v : InfinitePlace D.what₂.LL) : Matrix (NNIdx D R κ) (NNIdx D R κ) ℂ := fun i i' =>
  if i.1 = i'.1 then
    (twAbs D ell κ v i.1.1 : ℂ) * nfD κ (atFrame D ell v i.1.1 (bPoly D κ R i')) (atFrame D ell v i.1.1 (bPoly D κ R i))
  else 0
open Classical in

def NNc : HLat D.what₂.LL where
  V := NNIdx D R κ → D.what₂.LL
  ι := NNIdx D R κ
  decι := Classical.decEq _
  b := Pi.basisFun D.what₂.LL (NNIdx D R κ)
  X := fun v => frameOf (gramNN D ell κ R v)
  L := NNLat D ell κ R
end NN
section Std
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def intStd (n : ℕ) (ν : Fin n → ℕ) : Submodule (𝓞 K) (MvPolynomial (Fin n × Fin n) K) :=
  Submodule.map (mapAlgHom (Algebra.ofId (𝓞 K) K)).toLinearMap (Formalism.GradedWeylDivisibility.dualWeyl (𝓞 K) n n ν)
def polyStd (n : ℕ) (ν : Fin n → ℕ) : (Formalism.GradedWeylDivisibility.ssIdx n n ν → K) →ₗ[K] MvPolynomial (Fin n × Fin n) K where
  toFun x := ∑ i, x i • ssb K n ν i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
def nabStd (n : ℕ) (lam : DomWeight n) : HLat K where
  V := Formalism.GradedWeylDivisibility.ssIdx n n lam.natW → K
  ι := Formalism.GradedWeylDivisibility.ssIdx n n lam.natW
  decι := Classical.decEq _
  b := Pi.basisFun K _
  X := fun v => frameOf (fun i i' =>
    nfD (fun _ : Unit => lam) (rename (Prod.mk ()) (MvPolynomial.map v.embedding (ssb K n lam.natW i')))
      (rename (Prod.mk ()) (MvPolynomial.map v.embedding (ssb K n lam.natW i))))
  L := Submodule.comap ((polyStd n lam.natW).restrictScalars (𝓞 K)) (intStd n lam.natW)
def mu0 (n : ℕ) (lam : DomWeight n) : ℝ := (nabStd (K := K) n lam).mu
end Std
end Formalism.L2.Geo.Def


