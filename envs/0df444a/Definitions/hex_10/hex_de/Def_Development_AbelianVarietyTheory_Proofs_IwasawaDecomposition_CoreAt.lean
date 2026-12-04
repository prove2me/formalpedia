-- Prove2me | Definitions.hex_10.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoreAt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoreAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:51.505124+00:00
-- url     : https://prove2.me/theorems/10dece0b-60bd-568c-ae91-0e35721544d8
-- title:
--   Core At
-- statement:
--   Definitions and structural lemmas for Core At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoreAt.lean

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def DatEx (X : Stages) (f : Top.Fr X.B.toPre) (T : Top.TwDat X.B) : Prop :=
  ∀ (px : PreX X.B.toPre) (I : ColIn X.B px) (hX : X.B.fields.Ok), I.Ok → I.C = f → Set.range I.xi = T.set f → SelHalf I →
    GrpAt X I → VolTieG X.toD7 → ∀ Wt : Set X.B.places.Pl, Wt.Finite → (∀ w ∈ Wt, X.B.places.conj w ∈ Wt) →
      ∃ z : Dat X I hX T Wt, z.R.toRealDat.ExAt ∧ (famR X I hX (usedOf I T Wt) z.Xg z.tr).fam3.Ok3 1 ∧ GlobalTheory.RealGeo.InGeo z.geo
def CoreAt (X : Stages) (f : Top.Fr X.B.toPre) : Prop :=
  ∃ (C : Formalism.L2.Pj.CoreJ X.toD7) (_ : Algebra C.Q.c.F X.toD7.what₂.LL),
    (∀ y : C.Q.c.F, X.B.embLL (algebraMap C.Q.c.F X.toD7.what₂.LL y) = (y : ℂ)) ∧
    (∀ y : C.Q.c.F, algebraMap C.Q.c.F X.toD7.what₂.LL y ∈ X.B.LL0) ∧
    (∀ x ∈ X.B.Ks, ∃ y : C.Q.c.F, algebraMap C.Q.c.F X.toD7.what₂.LL y = x) ∧
    (∀ x : X.toD7.host.E, ∃ y : C.Q.c.F, algebraMap C.Q.c.F X.toD7.what₂.LL y = X.toD7.embE x) ∧
    Formalism.L2.Pj.LawsJ C ∧ Formalism.L2.Pj.LawsCore C.toCore ∧ Formalism.IndefR.FWT.AlgTie C ∧
    C.pb = (Top.Fr.at X f).P.pb ∧ Formalism.L2.Host.ValLL X.toD7 (Top.Fr.at X f) ∧
    ∀ (T' : Type) (L : Formalism.IndefR.Links.LevCh X.toD7 T') (μ : T'), L.Is μ → L.C = Top.Fr.at X f →
      ∀ (i : Fin X.toD7.R.m) (x : (AE X.toD7)ˣ), infPart X.toD7 (x : AE X.toD7) = 1 →
        ∃ y : C.Q.c.F, ((L.mu0 ((i : ℕ) + 1) x : Circle) : ℂ) = X.toD7.what₂.embLL (algebraMap C.Q.c.F X.toD7.what₂.LL y)
end GlobalTheory.Mem.R3
end


