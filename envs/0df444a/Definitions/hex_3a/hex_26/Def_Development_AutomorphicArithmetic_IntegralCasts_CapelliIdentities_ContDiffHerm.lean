-- Prove2me | Definitions.hex_3a.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContDiffHerm
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContDiffHerm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:00.296767+00:00
-- url     : https://prove2.me/theorems/3a266ceb-c293-556f-9768-58176c7cbfb4
-- title:
--   Cont Diff Herm
-- statement:
--   Definitions and structural lemmas for Cont Diff Herm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ContDiffHerm.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qj20.Mat :
    Nat → Nat → Type :=
    fun (k r : Nat) ↦
      Matrix
        (Fin
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                r)
              k)
            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
        (Fin
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                r)
              k)
            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
        Complex
noncomputable def UpperTheory.Reformulated.B.Qj20.Hpk :
    (k r : Nat) →
      Matrix
        (Fin
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                r)
              k)
            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
        (Fin
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                r)
              k)
            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
        Complex :=
    fun (k r : Nat)
        (i j :
          Fin
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  r)
                k)
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) ↦
      @ite Complex
        (And
          (@LT.lt Nat instLTNat
            (@Fin.val
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
              i)
            r)
          (@Eq Nat
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                i)
              (@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                j))
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                r)
              k)))
        (@instDecidableAnd
          (@LT.lt Nat instLTNat
            (@Fin.val
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
              i)
            r)
          (@Eq Nat
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                i)
              (@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                j))
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                r)
              k))
          ((@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                i).decLt
            r)
          (instDecidableEqNat
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                i)
              (@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                j))
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                r)
              k)))
        (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))
        (@ite Complex
          (And
            (@LT.lt Nat instLTNat
              (@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                j)
              r)
            (@Eq Nat
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i)
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  j))
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  r)
                k)))
          (@instDecidableAnd
            (@LT.lt Nat instLTNat
              (@Fin.val
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                j)
              r)
            (@Eq Nat
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i)
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  j))
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  r)
                k))
            ((@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  j).decLt
              r)
            (instDecidableEqNat
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i)
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  j))
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  r)
                k)))
          (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))
          (@ite Complex
            (And
              (@LE.le Nat instLENat r
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i))
              (And
                (@LE.le Nat instLENat
                  (@Fin.val
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    i)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) r k))
                (@Eq
                  (Fin
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                  i j)))
            (@instDecidableAnd
              (@LE.le Nat instLENat r
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i))
              (And
                (@LE.le Nat instLENat
                  (@Fin.val
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    i)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) r k))
                (@Eq
                  (Fin
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                  i j))
              (r.decLe
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i))
              (@instDecidableAnd
                (@LE.le Nat instLENat
                  (@Fin.val
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    i)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) r k))
                (@Eq
                  (Fin
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                  i j)
                ((@Fin.val
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                      i).decLe
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) r k))
                (instDecidableEqFin
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i j)))
            (@ite Complex
              (@Eq Nat
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) r k))
              (instDecidableEqNat
                (@Fin.val
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  i)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) r k))
              (@Neg.neg Complex Complex.instNeg (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))
              (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)))
            (@OfNat.ofNat Complex (nat_lit 0) (@Zero.toOfNat0 Complex Complex.instZero))))
noncomputable def UpperTheory.Reformulated.B.Qj20.inLie :
    (k r : Nat) → UpperTheory.Reformulated.B.Qj20.Mat k r → Prop :=
    fun (k r : Nat) (X : UpperTheory.Reformulated.B.Qj20.Mat k r) ↦
      @Eq
        (Matrix
          (Fin
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  r)
                k)
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
          (Fin
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  r)
                k)
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
          Complex)
        (@HAdd.hAdd
          (Matrix
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            Complex)
          (Matrix
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            Complex)
          (Matrix
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            Complex)
          (@instHAdd
            (Matrix
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex)
            (@Matrix.add
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex Complex.instAdd))
          (@HMul.hMul
            (Matrix
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex)
            (Matrix
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex)
            (Matrix
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex)
            (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex
              (Fin.fintype
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex.instMul Complex.instAddCommMonoid)
            (@Matrix.conjTranspose
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex
              (@InvolutiveStar.toStar Complex
                (@StarAddMonoid.toInvolutiveStar Complex
                  (@AddCommMonoid.toAddMonoid Complex
                    (@NonUnitalNonAssocSemiring.toAddCommMonoid Complex
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))))
                  (@StarRing.toStarAddMonoid Complex
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))
                    Complex.instStarRing)))
              X)
            (UpperTheory.Reformulated.B.Qj20.Hpk k r))
          (@HMul.hMul
            (Matrix
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex)
            (UpperTheory.Reformulated.B.Qj20.Mat k r)
            (Matrix
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex)
            (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex
              (Fin.fintype
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex.instMul Complex.instAddCommMonoid)
            (UpperTheory.Reformulated.B.Qj20.Hpk k r) X))
        (@OfNat.ofNat
          (Matrix
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            Complex)
          (nat_lit 0)
          (@Zero.toOfNat0
            (Matrix
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex)
            (@Matrix.zero
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex Complex.instZero)))
theorem UpperTheory.Reformulated.B.Qj20.aux4 :
    ∀ (n : Nat),
      @IsTopologicalRing (Matrix (Fin n) (Fin n) Complex)
        (@instTopologicalSpaceMatrix (Fin n) (Fin n) Complex
          (@UniformSpace.toTopologicalSpace Complex
            (@PseudoMetricSpace.toUniformSpace Complex
              (@SeminormedRing.toPseudoMetricSpace Complex
                (@SeminormedCommRing.toSeminormedRing Complex
                  (@NormedCommRing.toSeminormedCommRing Complex
                    (@CommCStarAlgebra.toNormedCommRing Complex instCommCStarAlgebraComplex)))))))
        (@Matrix.nonUnitalNonAssocRing (Fin n) Complex
          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing))
          (Fin.fintype n)) := by
  intro n
  infer_instance
noncomputable def UpperTheory.Reformulated.B.Qj20.RdV.{u_1} :
    {n : Nat} →
      {E : Type u_1} →
        [inst : NormedAddCommGroup E] →
          [@NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)] →
            Matrix (Fin n) (Fin n) Complex → (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E :=
    fun {n : Nat} {E : Type u_1} [inst : NormedAddCommGroup E]
        [inst_1 : @NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)]
        (X : Matrix (Fin n) (Fin n) Complex) (f : Matrix (Fin n) (Fin n) Complex → E) (g : Matrix (Fin n) (Fin n) Complex) ↦
      @deriv Real (@DenselyNormedField.toNontriviallyNormedField Real Real.denselyNormedField) E
        (@NormedAddCommGroup.toAddCommGroup E inst)
        (@NormedSpace.toModule Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)
          (@NormedSpace.complexToReal E (@NormedAddCommGroup.toSeminormedAddCommGroup E inst) inst_1))
        (@UniformSpace.toTopologicalSpace E
          (@PseudoMetricSpace.toUniformSpace E
            (@SeminormedAddCommGroup.toPseudoMetricSpace E (@NormedAddCommGroup.toSeminormedAddCommGroup E inst))))
        (fun (t : Real) ↦
          f
            (@HMul.hMul (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
              (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Fin n) (Fin n) (Fin n) Complex (Fin.fintype n) Complex.instMul
                Complex.instAddCommMonoid)
              g
              (@NormedSpace.exp (Matrix (Fin n) (Fin n) Complex)
                (@Matrix.instRing (Fin n) Complex (Fin.fintype n) (instDecidableEqFin n) Complex.instRing)
                (@instTopologicalSpaceMatrix (Fin n) (Fin n) Complex
                  (@UniformSpace.toTopologicalSpace Complex
                    (@PseudoMetricSpace.toUniformSpace Complex
                      (@SeminormedRing.toPseudoMetricSpace Complex
                        (@SeminormedCommRing.toSeminormedRing Complex
                          (@NormedCommRing.toSeminormedCommRing Complex
                            (@CommCStarAlgebra.toNormedCommRing Complex instCommCStarAlgebraComplex)))))))
                (UpperTheory.Reformulated.B.Qj20.aux4 n)
                (@HSMul.hSMul Complex (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
                  (@instHSMul Complex (Matrix (Fin n) (Fin n) Complex)
                    (@Matrix.smul (Fin n) (Fin n) Complex Complex (@instSMulOfMul Complex Complex.instMul)))
                  (↑t : Complex) X))))
        (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))
noncomputable def UpperTheory.Reformulated.B.Qj20.herm.{u_1} :
    {ι : Type u_1} → [Fintype ι] → Matrix ι ι Complex → (ι → Complex) → (ι → Complex) → Complex :=
    fun {ι : Type u_1} [inst : Fintype ι] (H : Matrix ι ι Complex) (v w : ι → Complex) ↦
      @dotProduct ι Complex inst Complex.instMul Complex.instAddCommMonoid
        (@Star.star (ι → Complex)
          (@Pi.instStarForall ι (fun (a : ι) ↦ Complex) fun (i : ι) ↦
            @InvolutiveStar.toStar Complex
              (@StarAddMonoid.toInvolutiveStar Complex
                (@AddCommMonoid.toAddMonoid Complex
                  (@NonUnitalNonAssocSemiring.toAddCommMonoid Complex
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))))
                (@StarRing.toStarAddMonoid Complex
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))
                  Complex.instStarRing)))
          w)
        (@Matrix.mulVec ι ι Complex
          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))
          inst H v)
noncomputable def UpperTheory.Reformulated.B.Qj20.bvec :
    {m : Nat} → Fin m → Fin m → Complex :=
    fun {m : Nat} (i : Fin m) ↦
      @Pi.single (Fin m) (fun (a : Fin m) ↦ Complex) (fun (i : Fin m) ↦ Complex.instZero) (instDecidableEqFin m) i
        (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))
theorem UpperTheory.Reformulated.B.Qj20.aux8 :
    ∀ (k r : Nat) (a : Fin r),
      @LT.lt Nat instLTNat (@Fin.val r a)
        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
            k)
          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intro k r a
  have := a.isLt
  omega
noncomputable def UpperTheory.Reformulated.B.Qj20.eI :
    (k r : Nat) →
      Fin r →
        Fin
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                r)
              k)
            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
    fun (k r : Nat) (a : Fin r) ↦
      @Fin.mk
        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
            k)
          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
        (@Fin.val r a) (UpperTheory.Reformulated.B.Qj20.aux8 k r a)
noncomputable def UpperTheory.Reformulated.B.Qj20.Top.{u_1} :
    {n : Nat} →
      {E : Type u_1} →
        [inst : NormedAddCommGroup E] →
          [@NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)] →
            (Fin n → Fin n → (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E) →
              Complex → Fin n → Fin n → (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E :=
    fun {n : Nat} {E : Type u_1} [inst : NormedAddCommGroup E]
        [inst_1 : @NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)]
        (Eop : Fin n → Fin n → (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E) (u : Complex)
        (a b : Fin n) (f : Matrix (Fin n) (Fin n) Complex → E) (g : Matrix (Fin n) (Fin n) Complex) ↦
      @HAdd.hAdd E E E
        (@instHAdd E
          (@AddCommMagma.toAdd E
            (@AddCommSemigroup.toAddCommMagma E
              (@AddCommMonoid.toAddCommSemigroup E
                (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))))))
        (@ite E (@Eq (Fin n) a b) (instDecidableEqFin n a b)
          (@HSMul.hSMul Complex E E
            (@instHSMul Complex E
              (@SMulZeroClass.toSMul Complex E
                (@AddZero.toZero E
                  (@AddZeroClass.toAddZero E
                    (@AddMonoid.toAddZeroClass E
                      (@SubNegMonoid.toAddMonoid E
                        (@AddGroup.toSubNegMonoid E
                          (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))))
                (@DistribSMul.toSMulZeroClass Complex E
                  (@AddMonoid.toAddZeroClass E
                    (@SubNegMonoid.toAddMonoid E
                      (@AddGroup.toSubNegMonoid E
                        (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))
                  (@DistribMulAction.toDistribSMul Complex E (@Semiring.toMonoid Complex Complex.instSemiring)
                    (@SubNegMonoid.toAddMonoid E
                      (@AddGroup.toSubNegMonoid E (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst))))
                    (@Module.toDistribMulAction Complex E Complex.instSemiring
                      (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))
                      (@NormedSpace.toModule Complex E Complex.instNormedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup E inst) inst_1))))))
            u (f g))
          (@OfNat.ofNat E (nat_lit 0)
            (@Zero.toOfNat0 E
              (@NegZeroClass.toZero E
                (@SubNegZeroMonoid.toNegZeroClass E
                  (@SubtractionMonoid.toSubNegZeroMonoid E
                    (@SubtractionCommMonoid.toSubtractionMonoid E
                      (@AddCommGroup.toDivisionAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst)))))))))
        (Eop a b f g)
noncomputable def UpperTheory.Reformulated.B.Qj20.qminorOp.{u_1} :
    {n : Nat} →
      {E : Type u_1} →
        [inst : NormedAddCommGroup E] →
          [@NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)] →
            {t : Nat} →
              (Fin n → Fin n → (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E) →
                (Fin t → Fin n) →
                  (Fin t → Fin n) → Complex → (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E :=
    fun {n : Nat} {E : Type u_1} [inst : NormedAddCommGroup E]
        [inst_1 : @NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)]
        {t : Nat} (Eop : Fin n → Fin n → (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E)
        (a b : Fin t → Fin n) (u : Complex) (f : Matrix (Fin n) (Fin n) Complex → E) ↦
      ∑ σ : Equiv.Perm (Fin t),
        @HSMul.hSMul Complex (Matrix (Fin n) (Fin n) Complex → E) (Matrix (Fin n) (Fin n) Complex → E)
          (@instHSMul Complex (Matrix (Fin n) (Fin n) Complex → E)
            (@Function.hasSMul (Matrix (Fin n) (Fin n) Complex) Complex E
              (@SMulZeroClass.toSMul Complex E
                (@AddZero.toZero E
                  (@AddZeroClass.toAddZero E
                    (@AddMonoid.toAddZeroClass E
                      (@SubNegMonoid.toAddMonoid E
                        (@AddGroup.toSubNegMonoid E
                          (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))))
                (@DistribSMul.toSMulZeroClass Complex E
                  (@AddMonoid.toAddZeroClass E
                    (@SubNegMonoid.toAddMonoid E
                      (@AddGroup.toSubNegMonoid E
                        (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))
                  (@DistribMulAction.toDistribSMul Complex E (@Semiring.toMonoid Complex Complex.instSemiring)
                    (@SubNegMonoid.toAddMonoid E
                      (@AddGroup.toSubNegMonoid E (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst))))
                    (@Module.toDistribMulAction Complex E Complex.instSemiring
                      (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))
                      (@NormedSpace.toModule Complex E Complex.instNormedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup E inst) inst_1)))))))
          (@Int.cast Complex Complex.instIntCast
            (@Units.val Int Int.instMonoid
              (@DFunLike.coe
                (@MonoidHom (Equiv.Perm (Fin t)) (@Units Int Int.instMonoid)
                  (@MulOneClass.toMulOne (Equiv.Perm (Fin t))
                    (@Monoid.toMulOneClass (Equiv.Perm (Fin t))
                      (@DivInvMonoid.toMonoid (Equiv.Perm (Fin t))
                        (@Group.toDivInvMonoid (Equiv.Perm (Fin t)) (@Equiv.Perm.permGroup (Fin t))))))
                  (@MulOneClass.toMulOne (@Units Int Int.instMonoid) (@Units.instMulOneClass Int Int.instMonoid)))
                (Equiv.Perm (Fin t)) (fun (x : Equiv.Perm (Fin t)) ↦ @Units Int Int.instMonoid)
                (@MonoidHom.instFunLike (Equiv.Perm (Fin t)) (@Units Int Int.instMonoid)
                  (@MulOneClass.toMulOne (Equiv.Perm (Fin t))
                    (@Monoid.toMulOneClass (Equiv.Perm (Fin t))
                      (@DivInvMonoid.toMonoid (Equiv.Perm (Fin t))
                        (@Group.toDivInvMonoid (Equiv.Perm (Fin t)) (@Equiv.Perm.permGroup (Fin t))))))
                  (@MulOneClass.toMulOne (@Units Int Int.instMonoid) (@Units.instMulOneClass Int Int.instMonoid)))
                (@Equiv.Perm.sign (Fin t) (instDecidableEqFin t) (Fin.fintype t)) σ)))
          (@List.foldr ((Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E)
            (Matrix (Fin n) (Fin n) Complex → E)
            (fun (T : (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E)
                (h : Matrix (Fin n) (Fin n) Complex → E) ↦
              T h)
            f
            (@List.ofFn ((Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E) t fun (k : Fin t) ↦
              @UpperTheory.Reformulated.B.Qj20.Top n E inst inst_1 Eop
                (@HSub.hSub Complex Complex Complex (@instHSub Complex Complex.instSub) u
                  (@Nat.cast Complex Complex.instNatCast (@Fin.val t k)))
                (a
                  (@DFunLike.coe (Equiv.Perm (Fin t)) (Fin t) (fun (x : Fin t) ↦ Fin t)
                    (@EquivLike.toFunLike (Equiv.Perm (Fin t)) (Fin t) (Fin t) (@Equiv.instEquivLike (Fin t) (Fin t))) σ k))
                (b k)))
theorem UpperTheory.Reformulated.B.Qj20.aux12 :
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).AtLeastTwo := by
  exact ⟨by decide⟩
noncomputable def UpperTheory.Reformulated.B.Qj20.hpart1 :
    {n : Nat} → Matrix (Fin n) (Fin n) Complex → Matrix (Fin n) (Fin n) Complex → Matrix (Fin n) (Fin n) Complex :=
    fun {n : Nat} (H Z : Matrix (Fin n) (Fin n) Complex) ↦
      @HSMul.hSMul Complex (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
        (@instHSMul Complex (Matrix (Fin n) (Fin n) Complex)
          (@Matrix.smul (Fin n) (Fin n) Complex Complex (@instSMulOfMul Complex Complex.instMul)))
        (@HDiv.hDiv Complex Complex Complex (@instHDiv Complex (@DivInvMonoid.toDiv Complex Complex.instDivInvMonoid))
          (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))
          (@OfNat.ofNat Complex (nat_lit 2)
            (@instOfNatAtLeastTwo Complex (nat_lit 2) Complex.instNatCast UpperTheory.Reformulated.B.Qj20.aux12)))
        (@HSub.hSub (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
          (@instHSub (Matrix (Fin n) (Fin n) Complex) (@Matrix.sub (Fin n) (Fin n) Complex Complex.instSub)) Z
          (@HMul.hMul (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
            (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Fin n) (Fin n) (Fin n) Complex (Fin.fintype n) Complex.instMul
              Complex.instAddCommMonoid)
            (@HMul.hMul (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
              (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Fin n) (Fin n) (Fin n) Complex (Fin.fintype n) Complex.instMul
                Complex.instAddCommMonoid)
              (@Inv.inv (Matrix (Fin n) (Fin n) Complex)
                (@Matrix.inv (Fin n) Complex (Fin.fintype n) (instDecidableEqFin n) Complex.commRing) H)
              (@Matrix.conjTranspose (Fin n) (Fin n) Complex
                (@InvolutiveStar.toStar Complex
                  (@StarAddMonoid.toInvolutiveStar Complex
                    (@AddCommMonoid.toAddMonoid Complex
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid Complex
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))))
                    (@StarRing.toStarAddMonoid Complex
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))
                      Complex.instStarRing)))
                Z))
            H))
noncomputable def UpperTheory.Reformulated.B.Qj20.hpart2 :
    {n : Nat} → Matrix (Fin n) (Fin n) Complex → Matrix (Fin n) (Fin n) Complex → Matrix (Fin n) (Fin n) Complex :=
    fun {n : Nat} (H Z : Matrix (Fin n) (Fin n) Complex) ↦
      @HSMul.hSMul Complex (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
        (@instHSMul Complex (Matrix (Fin n) (Fin n) Complex)
          (@Matrix.smul (Fin n) (Fin n) Complex Complex (@instSMulOfMul Complex Complex.instMul)))
        (@HDiv.hDiv Complex Complex Complex (@instHDiv Complex (@DivInvMonoid.toDiv Complex Complex.instDivInvMonoid))
          (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))
          (@HMul.hMul Complex Complex Complex (@instHMul Complex Complex.instMul)
            (@OfNat.ofNat Complex (nat_lit 2)
              (@instOfNatAtLeastTwo Complex (nat_lit 2) Complex.instNatCast UpperTheory.Reformulated.B.Qj20.aux12))
            Complex.I))
        (@HAdd.hAdd (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
          (@instHAdd (Matrix (Fin n) (Fin n) Complex) (@Matrix.add (Fin n) (Fin n) Complex Complex.instAdd)) Z
          (@HMul.hMul (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
            (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Fin n) (Fin n) (Fin n) Complex (Fin.fintype n) Complex.instMul
              Complex.instAddCommMonoid)
            (@HMul.hMul (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex) (Matrix (Fin n) (Fin n) Complex)
              (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Fin n) (Fin n) (Fin n) Complex (Fin.fintype n) Complex.instMul
                Complex.instAddCommMonoid)
              (@Inv.inv (Matrix (Fin n) (Fin n) Complex)
                (@Matrix.inv (Fin n) Complex (Fin.fintype n) (instDecidableEqFin n) Complex.commRing) H)
              (@Matrix.conjTranspose (Fin n) (Fin n) Complex
                (@InvolutiveStar.toStar Complex
                  (@StarAddMonoid.toInvolutiveStar Complex
                    (@AddCommMonoid.toAddMonoid Complex
                      (@NonUnitalNonAssocSemiring.toAddCommMonoid Complex
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))))
                    (@StarRing.toStarAddMonoid Complex
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))
                      Complex.instStarRing)))
                Z))
            H))
noncomputable def UpperTheory.Reformulated.B.Qj20.EabH.{u_1} :
    {n : Nat} →
      {E : Type u_1} →
        [inst : NormedAddCommGroup E] →
          [@NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)] →
            Matrix (Fin n) (Fin n) Complex →
              Fin n → Fin n → (Matrix (Fin n) (Fin n) Complex → E) → Matrix (Fin n) (Fin n) Complex → E :=
    fun {n : Nat} {E : Type u_1} [inst : NormedAddCommGroup E]
        [inst_1 : @NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)]
        (H : Matrix (Fin n) (Fin n) Complex) (a b : Fin n) (f : Matrix (Fin n) (Fin n) Complex → E)
        (g : Matrix (Fin n) (Fin n) Complex) ↦
      @HAdd.hAdd E E E
        (@instHAdd E
          (@AddCommMagma.toAdd E
            (@AddCommSemigroup.toAddCommMagma E
              (@AddCommMonoid.toAddCommSemigroup E
                (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))))))
        (@UpperTheory.Reformulated.B.Qj20.RdV n E inst inst_1
          (@UpperTheory.Reformulated.B.Qj20.hpart1 n H
            (@Matrix.single (Fin n) (Fin n) Complex (instDecidableEqFin n) (instDecidableEqFin n) Complex.instZero a b
              (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))
          f g)
        (@HSMul.hSMul Complex E E
          (@instHSMul Complex E
            (@SMulZeroClass.toSMul Complex E
              (@AddZero.toZero E
                (@AddZeroClass.toAddZero E
                  (@AddMonoid.toAddZeroClass E
                    (@SubNegMonoid.toAddMonoid E
                      (@AddGroup.toSubNegMonoid E
                        (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))))
              (@DistribSMul.toSMulZeroClass Complex E
                (@AddMonoid.toAddZeroClass E
                  (@SubNegMonoid.toAddMonoid E
                    (@AddGroup.toSubNegMonoid E (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))
                (@DistribMulAction.toDistribSMul Complex E (@Semiring.toMonoid Complex Complex.instSemiring)
                  (@SubNegMonoid.toAddMonoid E
                    (@AddGroup.toSubNegMonoid E (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst))))
                  (@Module.toDistribMulAction Complex E Complex.instSemiring
                    (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))
                    (@NormedSpace.toModule Complex E Complex.instNormedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup E inst) inst_1))))))
          Complex.I
          (@UpperTheory.Reformulated.B.Qj20.RdV n E inst inst_1
            (@UpperTheory.Reformulated.B.Qj20.hpart2 n H
              (@Matrix.single (Fin n) (Fin n) Complex (instDecidableEqFin n) (instDecidableEqFin n) Complex.instZero a b
                (@OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne))))
            f g))
noncomputable def UpperTheory.Reformulated.B.Qj20.xR :
    (k r m : Nat) →
      @LE.le Nat instLENat m r →
        Fin m →
          Fin
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  r)
                k)
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
    fun (k r m : Nat) (h : @LE.le Nat instLENat m r) (l : Fin m) ↦ UpperTheory.Reformulated.B.Qj20.eI k r (@Fin.castLE m r h l)
noncomputable def UpperTheory.Reformulated.B.Qj20.AAop.{u_1} :
    {E : Type u_1} →
      [inst : NormedAddCommGroup E] →
        [@NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)] →
          (k r m : Nat) →
            @LE.le Nat instLENat m r →
              Complex →
                (Matrix
                      (Fin
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                            k)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                      (Fin
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                            k)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                      Complex →
                    E) →
                  Matrix
                      (Fin
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                            k)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                      (Fin
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                            k)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                      Complex →
                    E :=
    fun {E : Type u_1} [inst : NormedAddCommGroup E]
        [inst_1 : @NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)]
        (k r m : Nat) (hm : @LE.le Nat instLENat m r) (u : Complex)
        (f :
          Matrix
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              Complex →
            E)
        (g :
          Matrix
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            Complex) ↦
      ∑ c :
        Fin m →
          Fin
            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  r)
                k)
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))),
        @ite E
          (@StrictMono (Fin m)
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            (@PartialOrder.toPreorder (Fin m) (@Fin.instPartialOrder m))
            (@PartialOrder.toPreorder
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (@Fin.instPartialOrder
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
            c)
          (@instDecidableStrictMonoOfForallForallForallLt (Fin m)
            (Fin
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            (@PartialOrder.toPreorder (Fin m) (@Fin.instPartialOrder m))
            (@PartialOrder.toPreorder
              (Fin
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (@Fin.instPartialOrder
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
            c
            (@Nat.decidableForallFin m
              (fun (a : Fin m) ↦
                ∀ (b : Fin m),
                  @LT.lt (Fin m) (@Preorder.toLT (Fin m) (@PartialOrder.toPreorder (Fin m) (@Fin.instPartialOrder m))) a b →
                    @LT.lt
                      (Fin
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                            k)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                      (@Preorder.toLT
                        (Fin
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                              k)
                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                        (@PartialOrder.toPreorder
                          (Fin
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                                k)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                          (@Fin.instPartialOrder
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                                k)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (c a) (c b))
              fun (a : Fin m) ↦
              @Nat.decidableForallFin m
                (fun (b : Fin m) ↦
                  @LT.lt (Fin m) (@Preorder.toLT (Fin m) (@PartialOrder.toPreorder (Fin m) (@Fin.instPartialOrder m))) a b →
                    @LT.lt
                      (Fin
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                            k)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                      (@Preorder.toLT
                        (Fin
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                              k)
                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                        (@PartialOrder.toPreorder
                          (Fin
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                                k)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                          (@Fin.instPartialOrder
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                                k)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (c a) (c b))
                fun (a_1 : Fin m) ↦
                @forall_prop_decidable
                  (@LT.lt (Fin m) (@Preorder.toLT (Fin m) (@PartialOrder.toPreorder (Fin m) (@Fin.instPartialOrder m))) a
                    a_1)
                  (fun
                      (a_2 :
                        @LT.lt (Fin m) (@Preorder.toLT (Fin m) (@PartialOrder.toPreorder (Fin m) (@Fin.instPartialOrder m)))
                          a a_1) ↦
                    @LT.lt
                      (Fin
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                            k)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                      (@Preorder.toLT
                        (Fin
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                              k)
                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                        (@PartialOrder.toPreorder
                          (Fin
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                                k)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                          (@Fin.instPartialOrder
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                  (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                                k)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (c a) (c a_1))
                  (@Fin.decLt m a a_1)
                  fun
                    (h :
                      @LT.lt (Fin m) (@Preorder.toLT (Fin m) (@PartialOrder.toPreorder (Fin m) (@Fin.instPartialOrder m))) a
                        a_1) ↦
                  (fun (a a_2 : Fin m) ↦
                      @Fin.decLt
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                            k)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                        (c a) (c a_2))
                    a a_1))
          (@HSMul.hSMul Complex E E
            (@instHSMul Complex E
              (@SMulZeroClass.toSMul Complex E
                (@AddZero.toZero E
                  (@AddZeroClass.toAddZero E
                    (@AddMonoid.toAddZeroClass E
                      (@SubNegMonoid.toAddMonoid E
                        (@AddGroup.toSubNegMonoid E
                          (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))))
                (@DistribSMul.toSMulZeroClass Complex E
                  (@AddMonoid.toAddZeroClass E
                    (@SubNegMonoid.toAddMonoid E
                      (@AddGroup.toSubNegMonoid E
                        (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))
                  (@DistribMulAction.toDistribSMul Complex E (@Semiring.toMonoid Complex Complex.instSemiring)
                    (@SubNegMonoid.toAddMonoid E
                      (@AddGroup.toSubNegMonoid E (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst))))
                    (@Module.toDistribMulAction Complex E Complex.instSemiring
                      (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))
                      (@NormedSpace.toModule Complex E Complex.instNormedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup E inst) inst_1))))))
            (@Matrix.det (Fin m) (instDecidableEqFin m) (Fin.fintype m) Complex Complex.commRing
              (@DFunLike.coe (Equiv (Fin m → Fin m → Complex) (Matrix (Fin m) (Fin m) Complex)) (Fin m → Fin m → Complex)
                (fun (x : Fin m → Fin m → Complex) ↦ Matrix (Fin m) (Fin m) Complex)
                (@EquivLike.toFunLike (Equiv (Fin m → Fin m → Complex) (Matrix (Fin m) (Fin m) Complex))
                  (Fin m → Fin m → Complex) (Matrix (Fin m) (Fin m) Complex)
                  (@Equiv.instEquivLike (Fin m → Fin m → Complex) (Matrix (Fin m) (Fin m) Complex)))
                (@Matrix.of (Fin m) (Fin m) Complex) fun (a l : Fin m) ↦
                @UpperTheory.Reformulated.B.Qj20.herm
                  (Fin
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                  (Fin.fintype
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                  (UpperTheory.Reformulated.B.Qj20.Hpk k r)
                  (@Matrix.mulVec
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    Complex
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Complex
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Complex
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Complex Complex.instNonUnitalCommRing)))
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    g
                    (@UpperTheory.Reformulated.B.Qj20.bvec
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                      (c l)))
                  (@UpperTheory.Reformulated.B.Qj20.bvec
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                        k)
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                    (UpperTheory.Reformulated.B.Qj20.eI k r (@Fin.castLE m r hm a)))))
            (@UpperTheory.Reformulated.B.Qj20.qminorOp
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                  k)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
              E inst inst_1 m
              (@UpperTheory.Reformulated.B.Qj20.EabH
                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                    k)
                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                E inst inst_1 (UpperTheory.Reformulated.B.Qj20.Hpk k r))
              (UpperTheory.Reformulated.B.Qj20.xR k r m hm) c u f g))
          (@OfNat.ofNat E (nat_lit 0)
            (@Zero.toOfNat0 E
              (@NegZeroClass.toZero E
                (@SubNegZeroMonoid.toNegZeroClass E
                  (@SubtractionMonoid.toSubNegZeroMonoid E
                    (@SubtractionCommMonoid.toSubtractionMonoid E
                      (@AddCommGroup.toDivisionAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))))))))
section helpers
namespace UpperTheory.Reformulated.B.Qj20
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end UpperTheory.Reformulated.B.Qj20
end helpers


