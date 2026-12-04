-- Prove2me | Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:57:03.459737+00:00
-- url     : https://prove2.me/theorems/a5535e68-60b9-5399-82d3-cc527e5bad42
-- title:
--   Restrict Jumps
-- statement:
--   Definitions and structural lemmas for Restrict Jumps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
namespace GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
def resLt {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL) : Lt K' LL where
  V := T.V
  acg := T.acg
  modLL := T.modLL
  modQp := T.modQp
  towQp := T.towQp
  modO := T.modO
  towO := T.towO
  top := T.top
  cadd := T.cadd
  csmul := T.csmul
  mtop := T.mtop
  fdim := T.fdim
  ρ := T.ρ.comp (Subgroup.inclusion (GK_le hle))
  cont := fun x => (T.cont x).comp (continuous_subtype_val.subtype_mk _)
  L := { T := T.L.T
         stable := fun g x hx => T.L.stable _ x hx
         fg := T.L.fg
         free := T.L.free
         span := T.L.span }
def eMap {K K' : FinExt l} (hle : K.1 ≤ K'.1) (H : Subgroup ↥(GK K)) (H' : Subgroup ↥(GK K'))
    (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ H) : ↥H' → ↥H :=
  fun g => ⟨⟨((g : ↥(GK K')) : GQ l), GK_le hle (g : ↥(GK K')).2⟩, hm _⟩
end GlobalTheory.NL.CrystallineBase
namespace GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
def fMap {K K' : FinExt l} (H : Subgroup ↥(GK K)) (H' : Subgroup ↥(GK K'))
    (hm : ∀ g : ↥H, ((g : ↥(GK K)) : GQ l) ∈ GK K') (htop : H' = ⊤) : ↥H → ↥H' :=
  fun g => ⟨⟨((g : ↥(GK K)) : GQ l), hm g⟩, by rw [htop]; trivial⟩
end GlobalTheory.NL.CrystallineBase
namespace GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
def toTW {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL) (x : TW (RW LL) (resLt (K := K) (K' := K') (LL := LL) hle T)) : TW (RW LL) T := x
def Zf {P : LocPrime l} (AI : LocAinf l P) {K LL : FinExt l} (T : Lt K LL) (H : Subgroup ↥(GK K))
    (c : ↥(latticeCocycles (resLat T H))) (b : TW (RW LL) T) (g : ↥H) : TW (RW LL) T :=
  (1 : RW LL) ⊗ₜ[↥(OL LL)] (⟨(c : ↥H → T.V) g, GlobalTheory.HerrClassMaps.mem_T c g⟩ : ↥T.L.T) +
    (TWact (AI.gRW LL ((g : ↥(GK K)) : GQ l)) T (g : ↥(GK K)) b - b)
def fHom {K K' : FinExt l} (H : Subgroup ↥(GK K)) (H' : Subgroup ↥(GK K'))
    (hm : ∀ g : ↥H, ((g : ↥(GK K)) : GQ l) ∈ GK K') (htop : H' = ⊤) : ↥H →* ↥H' where
  toFun := fMap H H' hm htop
  map_one' := rfl
  map_mul' := fun _ _ => rfl
end GlobalTheory.NL.CrystallineBase


