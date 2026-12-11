-- Prove2me | solution 1 for FourDimCert.sign_root_xL_yL_zL
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:40:35.481933+00:00
-- url     : https://prove2.me/submissions/5070c4f6-467e-4195-bf9b-7ead06a2563c

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate
import Theorems.hex_7e.hex_5f.Thm_FourDimCert_sign_root_xL_yL_zL_xL
import Theorems.hex_b7.hex_f4.Thm_FourDimCert_sign_root_xL_yL_zL_xR

set_option autoImplicit false
set_option maxRecDepth 8192

open Bernstein FourDimCert

private theorem check_split (d g : Degrees) (b : Box) (poly gram : IntTensor)
    (axis : Axis) (left right : SignTree)
    (hl : checkTree d g (b.half axis false) (bisectCoefficients d poly axis false)
      (bisectCoefficients g gram axis false) left = true)
    (hr : checkTree d g (b.half axis true) (bisectCoefficients d poly axis true)
      (bisectCoefficients g gram axis true) right = true) :
    checkTree d g b poly gram (.split axis left right) = true := by
  simp [checkTree, hl, hr]

theorem solution : Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y false) .z false)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y false) .z false)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y false) .z false)
    (.split .x
      (.split .y
        (.outsideGram)
        (.split .z
          (.outsideGram)
          (.split .y
            (.polynomial)
            (.split .z
              (.polynomial)
              (.split .y
                (.split .x
                  (.polynomial)
                  (.polynomial))
                (.split .z
                  (.polynomial)
                  (.split .x
                    (.split .x
                      (.outsideGram)
                      (.polynomial))
                    (.polynomial))))))))
      (.split .y
        (.split .x
          (.split .z
            (.outsideGram)
            (.polynomial))
          (.outsideOrder))
        (.split .z
          (.split .y
            (.polynomial)
            (.outsideOrder))
          (.split .x
            (.split .y
              (.polynomial)
              (.split .z
                (.polynomial)
                (.polynomial)))
            (.split .x
              (.polynomial)
              (.split .y
                (.outsideOrder)
                (.polynomial))))))) = true := by
  apply check_split
  · exact FourDimCert.sign_root_xL_yL_zL_xL
  · exact FourDimCert.sign_root_xL_yL_zL_xR

#print axioms solution
