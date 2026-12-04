-- Prove2me | Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:09:05.86014+00:00
-- url     : https://prove2.me/theorems/486da275-52f3-574c-bc70-4622a68bc74f
-- title:
--   Sixth Decomposition
-- statement:
--   Definitions and structural lemmas for Sixth Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
namespace GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
section Alg
variable {Γ : Type} [Group Γ] {K : Type} [Field K]
noncomputable def strRep {a : ℕ} (ρ : Γ →* GL (Fin a) K) (e : Γ →* Kˣ) : (d : ℕ) → Γ →* GL (Fin (a * d)) K
  | 0 => 1
  | d + 1 => sumRep (strRep ρ e d) (twGL ρ (e ^ d))
noncomputable def rkL {CG : ℕ → Type} : List (Part CG) → ℕ
  | [] => 0
  | p :: L => p.a * p.d + rkL L
noncomputable def listRep {CG : ℕ → Type} (Rp : ∀ p : Part CG, Γ →* GL (Fin p.a) K) (e : Γ →* Kˣ) :
    (L : List (Part CG)) → Γ →* GL (Fin (rkL L)) K
  | [] => 1
  | p :: L => sumRep (strRep (Rp p) e p.d) (listRep Rp e L)
end Alg
end GlobalTheory.StringDecomp
namespace GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
section Frob
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
end Frob
end GlobalTheory.StringDecomp
namespace GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
section Eps
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
noncomputable def epsQU : G H.E N.Om →* (Qbar (N.l i))ˣ :=
  (Units.map (iotaOQ N A i).toMonoidHom).comp (Formalism.MainNotions.N.Glob.epsO N i)
end Eps
end GlobalTheory.StringDecomp
namespace GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
end GlobalTheory.StringDecomp


