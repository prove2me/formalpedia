-- Prove2me | Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:52:50.999815+00:00
-- url     : https://prove2.me/theorems/17336fb3-2199-59cf-a61b-6c2276dc4473
-- title:
--   Block Ends
-- statement:
--   Definitions and structural lemmas for Block Ends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BlockEnds.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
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
namespace Formalism.MainNotions.S
open NumberField Formalism.BasicNotions
section Generic
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
def brS (x y : S.V) : E := S.hT y x
def perpS (U : Submodule E S.V) : Submodule E S.V where
  carrier := {y | ∀ x ∈ U, S.hT x y = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [map_add, ha x hx, hb x hx]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro c a ha x hx
    simp [map_smul, ha x hx]
structure FlagG (r : ℕ) (T : E) where
  e : Fin r → S.V
  z : S.V
  e_indep : LinearIndependent E e
  e_iso : ∀ a b, S.hT (e a) (e b) = 0
  z_orth : ∀ a, S.hT (e a) z = 0
  z_norm : S.hT z z = -T
variable {S} {r : ℕ} {T : E}
def FlagG.fvec (F : FlagG S r T) : Fin (r + 1) → S.V := Fin.snoc (α := fun _ => S.V) F.e F.z
def FlagG.Xa (F : FlagG S r T) (a : ℕ) : Submodule E S.V :=
  Submodule.span E (F.e '' {i | i.1 < a})
def FlagG.X (F : FlagG S r T) : Submodule E S.V := Submodule.span E (Set.range F.e)
def FlagG.Xplus (F : FlagG S r T) : Submodule E S.V := F.X ⊔ Submodule.span E {F.z}
def FlagG.XplusPerp (F : FlagG S r T) : Submodule E S.V := perpS S F.Xplus
def FlagG.coefX (F : FlagG S r T) (y : S.V) (a : Fin r) : E := by
  classical
  exact if h : y ∈ Submodule.span E (Set.range F.e) then (F.e_indep.repr ⟨y, h⟩) a else 0
def FlagG.level (F : FlagG S r T) (x : S.V) : ℕ := sInf {a | x ∈ F.Xa a}
def Zhat {T' : E} (F : FlagG S r T) (F' : FlagG S r T') : Matrix (Fin (r + 1)) (Fin (r + 1)) E :=
  fun a b => brS S (F'.fvec b) (F.fvec a)
def leadMinorE {N : ℕ} (A : Matrix (Fin N) (Fin N) E) (l : ℕ) : E := by
  classical
  exact if h : l ≤ N then (A.submatrix (Fin.castLE h) (Fin.castLE h)).det else 0
def Dl {T' : E} (F : FlagG S r T) (F' : FlagG S r T') (l : ℕ) : E := leadMinorE (Zhat F F') l
def Gflag {T' : E} (F : FlagG S r T) (F' : FlagG S r T') : E :=
  Dl F F' (r + 1) * star (Dl F F' (r + 1)) - T * T' * (Dl F F' r * star (Dl F F' r))
def Isp {T' : E} (F : FlagG S r T) (F' : FlagG S r T') : Submodule E S.V := F.X ⊓ F'.X
def LieU (S : HSpace E) : Set (S.V →ₗ[E] S.V) := {Y | ∀ x y, S.hT (Y x) y + S.hT x (Y y) = 0}
def FlagG.LieN (F : FlagG S r T) : Set (S.V →ₗ[E] S.V) :=
  {Y | Y ∈ LieU S ∧ (∀ a : ℕ, 1 ≤ a → a ≤ r → ∀ x ∈ F.Xa a, Y x ∈ F.Xa (a - 1)) ∧
    ∀ x ∈ perpS S F.X, Y x ∈ F.X}
def FlagG.ell (F : FlagG S r T) (Y : S.V →ₗ[E] S.V) : E :=
  ∑ i : Fin r, F.coefX (Y (F.fvec i.succ)) i
def FlagG.dpsi (K : Type) [Field K] [Algebra K E] (F : FlagG S r T) (Y : S.V →ₗ[E] S.V) : K :=
  Algebra.trace K E (F.ell Y)
def Relevant (K : Type) [Field K] [Algebra K E] {T' : E} (F : FlagG S r T) (F' : FlagG S r T') :
    Prop :=
  ∀ Y ∈ F.LieN ∩ F'.LieN, F.dpsi K Y = F'.dpsi K Y
def xv (S : HSpace E) (x v : S.V) : S.V →ₗ[E] S.V where
  toFun y := brS S y v • x - brS S y x • v
  map_add' y y' := by simp only [brS, map_add, add_smul]; abel
  map_smul' c y := by simp [brS, map_smul, smul_sub, mul_smul]
def blockEnds {T' : E} (F : FlagG S r T) (F' : FlagG S r T') (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 j).filter (fun l => Dl F F' l ≠ 0)
def frameExp (r l : ℕ) : ℕ := ∑ a ∈ Finset.Icc 1 l, (r + 1 - a)
def Nloc (dd : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (r l : ℕ) (x : E) : ℚ :=
  FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) x *
    dd ^ (-(2 * (frameExp r l : ℤ))))
def absReal (rd : ℝ) (τ : E →+* ℂ) (r l : ℕ) (x : E) : ℝ :=
  ‖τ x‖ * rd ^ (-(2 * (frameExp r l : ℝ)))
end Generic
section D7
variable (D : D7)
@[reducible] def starE : StarRing D.host.E := D.host.cmStar
attribute [local instance] starE
abbrev VS : HSpace D.host.E := D.sp.Y 0
abbrev FlagS (u : D.what₂.Word) : Type :=
  FlagG (VS D) D.R.rS ((((D.mem u).A.T : ℕ) : D.host.E))
def ddS : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E :=
  ((Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F)) :
    Ideal (𝓞 D.host.E)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E)
def embS (τ : D.what₂.Tau) : D.host.E →+* ℂ :=
  D.host.emb ((D.eTau τ : D.R.Psi) : D.R.GG)
end D7
end Formalism.MainNotions.S


