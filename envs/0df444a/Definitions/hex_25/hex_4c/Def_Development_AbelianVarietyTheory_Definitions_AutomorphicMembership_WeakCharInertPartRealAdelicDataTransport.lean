-- Prove2me | Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:54:05.59349+00:00
-- url     : https://prove2.me/theorems/254c9e11-8641-5fdf-9c1a-5d20315f1dd2
-- title:
--   Weak Char Inert Part Real Adelic Data Transport
-- statement:
--   Definitions and structural lemmas for Weak Char Inert Part Real Adelic Data Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WeakCharInertPartRealAdelicDataTransport.lean

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
namespace GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Tr
def piSigmaIso {ι : Type} {P P' : ι → Type} (M : ι → Type) [∀ k, Group (M k)] (e : ∀ k, P k ≃ P' k) :
    (∀ kv : Σ k, P k, M kv.1) ≃* (∀ kv : Σ k, P' k, M kv.1) where
  toFun g kv := g ⟨kv.1, (e kv.1).symm kv.2⟩
  invFun g kv := g ⟨kv.1, e kv.1 kv.2⟩
  left_inv g := by
    funext ⟨k, v⟩
    exact congrArg (β := M k) (fun w : P k => g (Sigma.mk k w)) ((e k).symm_apply_apply v)
  right_inv g := by
    funext ⟨k, v⟩
    exact congrArg (β := M k) (fun w : P' k => g (Sigma.mk k w)) ((e k).apply_symm_apply v)
  map_mul' _ _ := rfl
variable {B : Base} {C : Cols B}
def grpIso {a b : Late B C} (e : ∀ k, a.D.nd.PlG k ≃ b.D.nd.PlG k) : G0g a.D.nd ≃* G0g b.D.nd :=
  (by with_unfolding_all exact ((piSigmaIso (fun k : Fin 2 => GL (Fin a.D.R.r) (ZMod (a.D.host.g k))) e) :))
structure SameGrp (a b : Late B C) where

  e : ∀ k, a.D.nd.PlG k ≃ b.D.nd.PlG k

  pl : ∀ k v, (b.D.naut.plGw k (e k v) : HeightOneSpectrum (𝓞 B.host.E)) = a.D.naut.plGw k v

  e0 : ∀ g, b.D.ntypes.e0.coeff (grpIso e g) = a.D.ntypes.e0.coeff g
abbrev SameGrp.iso {a b : Late B C} (s : SameGrp a b) : G0g a.D.nd ≃* G0g b.D.nd := grpIso s.e
def SameGrp.ofN {W : RowsRest B C} (N : NStage B C W) (V V' : DivStage B C W) (S S' : SStage B C W) (G G' : GJStage B C) :
    SameGrp ⟨W, V, S, N, G⟩ ⟨W, V', S', N, G'⟩ :=
  ⟨fun _ => Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩
def SameGrp.symm {a b : Late B C} (s : SameGrp a b) : SameGrp b a where
  e k := (s.e k).symm
  pl k v := (s.pl k ((s.e k).symm v)).symm.trans (congrArg (b.D.naut.plGw k) ((s.e k).apply_symm_apply v))
  e0 g := (s.e0 _).symm.trans (congrArg b.D.ntypes.e0.coeff (s.iso.apply_symm_apply g))
namespace Tr
variable {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {b} in

def _root_.GlobalTheory.Mem.R3.SameGrp.back (s : SameGrp a b) : (Σ k : Fin 2, b.D.nd.PlG k) ≃ (Σ k : Fin 2, a.D.nd.PlG k) :=
  Equiv.sigmaCongrRight fun k => (s.e k).symm
def GrpCl (D : D7) (Pg : Finset (Pl D.host.E)) (c : G → ℂ) (Dv : Fin 2 → Pl D.host.E → Prop) (eG : G ≃* G0 Pg D.R.r)
    (eR : G ≃* G0g D.nd) : Prop :=
  ∃ (plg : (Σ k : Fin 2, D.nd.PlG k) ≃ Pg) (iso : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), ZMod (D.host.g kv.1) ≃+* kP (plg kv).1),
    (∀ kv, ((plg kv : Pg) : Pl D.host.E) = D.naut.plGw kv.1 kv.2) ∧ (∀ g, c g = D.ntypes.e0.coeff (eR g)) ∧
    (∀ kv, Dv kv.1 (plg kv).1) ∧
    ∀ g kv, eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) (eR g kv)
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
section Two
variable {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} {R : RealDat a.D A Ks} {F : Face a.D A}
end Two
variable {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m}
section Kept
variable {R : RealDat a.D A.A Ks} {F : Face a.D A.A}
end Kept
variable {R : RealDat3 a.D A Ks} {F : Face3 a.D A}
end Tr
end GlobalTheory.Mem.R3
end


