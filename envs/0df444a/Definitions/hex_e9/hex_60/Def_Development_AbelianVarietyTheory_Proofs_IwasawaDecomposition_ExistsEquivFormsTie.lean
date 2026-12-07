-- Prove2me | Definitions.hex_e9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivFormsTie
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivFormsTie
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:29:13.66108+00:00
-- url     : https://prove2.me/theorems/e960c4ee-bea4-52cc-9765-44d5baa7d4a9
-- title:
--   Exists Equiv Forms Tie
-- statement:
--   Definitions and structural lemmas for Exists Equiv Forms Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEquivFormsTie.lean

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfBases
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormClassSumPrincipalEqCardMulLevelStatement
import Definitions.hex_67.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainLevelFamilyExtension
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTrueColsRowInt
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3
open scoped ComplexOrder Matrix
namespace GlobalTheory.Mem.ColTie
section Mat
end Mat
section Gen
def StarCx {X : Fields} (σ : X.K →+* ℂ) : Prop := ∀ x, σ (star x) = starRingEnd ℂ (σ x)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) (hX : X.Ok)
abbrev HPm : Matrix (Fin (dimP W Ch sel mu P hX)) (Fin (dimP W Ch sel mu P hX)) X.K :=
  (csdK W Ch sel mu hX).lvlH (actK W Ch sel mu hX) P.grp P.chr
abbrev EPm : Matrix (Fin (csdK W Ch sel mu hX).dim) (Fin (dimP W Ch sel mu P hX)) X.K :=
  (csdK W Ch sel mu hX).lvlE (actK W Ch sel mu hX) P.grp P.chr
abbrev NabP : Submodule (𝓞 X.K) (Fin (dimP W Ch sel mu P hX) → X.K) :=
  (csdK W Ch sel mu hX).lvlNab (actK W Ch sel mu hX) P.grp P.chr
abbrev eP (i : Fin (dimP W Ch sel mu P hX)) : Fin (dimP W Ch sel mu P hX) → X.K := Pi.single i 1
end Gen
section Fam
variable {B : Base} {px : PreX B.toPre} (I : TC B px) (hX : B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc B px → B.LL))
  (tr : TrI B px) (t : TupU I U)
end Fam
section TC
attribute [local instance] starE
variable {B : Base} {px : PreX B.toPre} (I : TC B px)
abbrev jT (u : B.Word) (a : I.ι) (hd : Disjoint (B.primes px).vGs (I.Q a)) (hX : B.fields.Ok) :=
  jPer B.wts I.Ch I.sel (I.tup a) I.Ps hX (I.perIn u a).b0 (I.perIn u a).til (I.perIn u a).ext (I.perIn u a).tz
    (I.perIn u a).H hd (sig B)
end TC
end GlobalTheory.Mem.ColTie


