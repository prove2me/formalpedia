-- Prove2me | Definitions.hex_41.hex_14.Def_Formalism_LocalToGlobal_Columns_TwQSurj
-- name    : Formalism_LocalToGlobal_Columns_TwQSurj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T17:27:03.376283+00:00
-- url     : https://prove2.me/theorems/41143823-359a-5a5e-a528-b2d2bad8083c
-- title:
--   Tw QSurj
-- statement:
--   Definitions and structural lemmas for Tw QSurj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQSurj.lean

import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG
section QSurj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
variable (ST SG Q) in

structure QOff : Prop where
  off : ∀ (P : Q) (P' : Pl E), P' ∈ ST ∨ P' ∈ SG → ¬ IsOver (qv F P.1) P'
  inj : ∀ P P' : Q, qv F P.1 = qv F P'.1 → P = P'
def QIntGL {v : HeightOneSpectrum (𝓞 F)} (k : GL (Fin n) (v.adicCompletion F)) : Prop :=
  (∀ i j, ((k : Matrix (Fin n) (Fin n) _) i j) ∈ v.adicCompletionIntegers F) ∧
    (∀ i j, (((k⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) i j) ∈ v.adicCompletionIntegers F)
variable (ST SG) in

def FrLat (q : QLoc hc n Q Θ) : Prop :=
  ∀ (x : UAd hc n) (p : DecoF E n ST SG Q), decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = p.deco → ∀ P : Q,
    QIntGL ((bc (q.phi P) (qGL n (p.fr P)))⁻¹ * q.at P x)
def QLift (q : QLoc hc n Q Θ) : Prop :=
  ∀ (P : Q) (k : GL (Fin n) ((qv F P.1).adicCompletion F)), QIntGL k →
    ∃ κ : GL (Fin n) (E ⊗[F] (qv F P.1).adicCompletion F),
      κ ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) ((qv F P.1).adicCompletion F) ∧
      κ ∈ stabGL (Formalism.L2.Herm.locL (qv F P.1) (stdLat E n)) ∧
      bc ((RingHom.fst _ _).comp (q.sp P).toRingHom) κ = k
end QSurj
end Formalism.L2.Col


